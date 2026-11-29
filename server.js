'use strict';
/* Servidor do modo online de "Punhos do Amanhã" — Node 18+, SEM dependências (sem npm install).
   Rodar:  node server.js        (porta: variável PORT, padrão 8080)
   Verificar: abrir http://SEU-ENDERECO/health no navegador -> {"ok":true,...}
   Autoridade do servidor: vida/morte/respawn de inimigos e chefes, dano aceito (com limites),
   XP e Beli (uma única vez por morte). Movimento dos inimigos: calculado pelo jogador mais próximo
   (o "dono" do inimigo) e retransmitido; o servidor valida e escolhe o dono. */
const http = require('http'), crypto = require('crypto');
const PORT = +process.env.PORT || 8080, MAX_PLAYERS = 8, GRACE_MS = 60000;
const DMG_BUCKET = 30000, DMG_REFILL = 8000, HIT_RANGE = 95;     // limites anti-trapaça (ajustáveis)

// Mesma ordem de criação do jogo (spawnEnemies): 28 inimigos. resp = segundos para voltar (0 = onda dos bandidos).
const D = {
  bandit: { hp: 70, xp: 15, beli: 25, lv: [1, 5], resp: 0 }, banditLeader: { hp: 600, xp: 250, beli: 400, lv: [10, 10], resp: 60 },
  monkey: { hp: 260, xp: 55, beli: 60, lv: [10, 14], resp: 12 }, gorilla: { hp: 900, xp: 140, beli: 150, lv: [20, 25], resp: 15 },
  gorillaKing: { hp: 5000, xp: 3200, beli: 3000, lv: [30, 30], resp: 90 }, pirate: { hp: 1500, xp: 220, beli: 220, lv: [30, 35], resp: 14 },
  brute: { hp: 3200, xp: 420, beli: 380, lv: [38, 45], resp: 16 }, bobby: { hp: 12000, xp: 9500, beli: 9000, lv: [55, 55], resp: 100 }
};
const ORDER = [...Array(3).fill('bandit'), 'banditLeader', ...Array(6).fill('monkey'), ...Array(5).fill('gorilla'), 'gorillaKing',
  ...Array(6).fill('pirate'), ...Array(5).fill('brute'), 'bobby'];
const rnd = (a, b) => a + Math.random() * (b - a), fin = (...v) => v.every(Number.isFinite);
const clean = (s, n) => String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f<>]/g, '').trim().slice(0, n);
const rid = n => crypto.randomBytes(n).toString('hex');

const sessions = new Map(), byToken = new Map(), rooms = new Map(), fails = new Map();

/* ---------- WebSocket mínimo (RFC 6455, texto) ---------- */
function frame(op, payload) {
  const b = Buffer.from(payload || ''), n = b.length;
  const h = n < 126 ? Buffer.from([0x80 | op, n]) : n < 65536 ? Buffer.from([0x80 | op, 126, n >> 8, n & 255]) : null;
  return h ? Buffer.concat([h, b]) : null;
}
function wsSend(ws, obj) { if (ws && !ws.dead && ws.socket.writable) { const f = frame(1, JSON.stringify(obj)); if (f) ws.socket.write(f); } }
function parse(ws, chunk) {
  ws.buf = Buffer.concat([ws.buf, chunk]);
  while (ws.buf.length >= 2) {
    const b = ws.buf, op = b[0] & 15, masked = !!(b[1] & 128); let len = b[1] & 127, o = 2;
    if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); o = 4; } else if (len === 127) return ws.socket.destroy();
    if (len > 16384 || !masked) return ws.socket.destroy();
    if (b.length < o + 4 + len) return;
    const mask = b.slice(o, o + 4), data = Buffer.from(b.slice(o + 4, o + 4 + len)); for (let i = 0; i < len; i++) data[i] ^= mask[i & 3];
    ws.buf = b.slice(o + 4 + len);
    if (op === 8) { ws.socket.end(frame(8, '')); return; }
    if (op === 9) { ws.socket.write(frame(10, data.toString())); continue; }
    if (op === 10) { ws.alive = true; continue; }
    if (op === 1) onText(ws, data.toString('utf8'));
  }
}

/* ---------- Salas ---------- */
const hashPass = (p, salt) => crypto.scryptSync(p, salt, 32);
function newWorld() {
  return ORDER.map((key, id) => { const lv = Math.round(rnd(D[key].lv[0], D[key].lv[1])), maxHp = Math.round(D[key].hp * (1 + lv * 0.02));
    return { id, key, lv, maxHp, hp: maxHp, dead: false, deadAt: 0, owner: null, x: null, z: null, hitBy: new Set(), dirty: false }; });
}
const view = r => ({ name: r.name, max: MAX_PLAYERS, host: r.host, players: [...r.players.values()].map(s => ({ id: s.id, nick: s.nick, state: s.state })) });
const worldView = r => r.world.map(e => ({ id: e.id, key: e.key, lv: e.lv, maxHp: e.maxHp, hp: e.hp, dead: e.dead, x: e.x, z: e.z, owner: e.owner }));
function bcast(r, type, data, except) { for (const s of r.players.values()) if (s.id !== except) wsSend(s.ws, { type, v: 1, data }); }
const err = (s, code, message) => wsSend(s.ws, { type: 'ERROR', v: 1, data: { code, message } });
function leaveRoom(s, reason) {
  const r = s.room; if (!r) return; s.room = null; r.players.delete(s.id);
  for (const e of r.world) { e.hitBy.delete(s.id); if (e.owner === s.id) e.owner = null; }
  if (!r.players.size) { rooms.delete(r.key); return; }
  if (r.host === s.id) { r.host = r.players.keys().next().value; bcast(r, 'HOST_CHANGED', { host: r.host }); }
  bcast(r, 'PLAYER_LEFT', { id: s.id, reason: reason || 'left' }); electOwners(r);
}
function enter(s, r) {
  s.room = r; s.state = null; r.players.set(s.id, s); if (!r.host) r.host = s.id;
  wsSend(s.ws, { type: 'ROOM_JOINED', v: 1, data: { room: view(r), you: s.id, world: worldView(r) } });
  bcast(r, 'PLAYER_JOINED', { id: s.id, nick: s.nick }, s.id);
}
function electOwners(r) {
  let changed = false;
  for (const e of r.world) {
    if (e.dead) continue; let best = null, bd = 1e9, cur = e.owner && r.players.get(e.owner), cd = 1e9;
    const ex = e.x, ez = e.z;
    for (const p of r.players.values()) { if (!p.state || ex == null) continue; const d = Math.hypot(p.state.x - ex, p.state.z - ez); if (d < bd) { bd = d; best = p; } if (p === cur) cd = d; }
    const pick = (cur && cd <= bd + 15) ? cur.id : (best && bd < 260 ? best.id : (cur ? cur.id : (r.players.keys().next().value || null)));
    if (pick !== e.owner) { e.owner = pick; changed = true; }
  }
  if (changed) bcast(r, 'ENEMY_OWNERS', { o: r.world.map(e => e.owner) });
}
function killEnemy(r, e) {
  e.dead = true; e.deadAt = Date.now(); const who = [...e.hitBy].filter(id => r.players.has(id)), d = D[e.key];
  bcast(r, 'ENEMY_DEAD', { id: e.id, who, xp: Math.round(d.xp * (1 + e.lv * 0.03)), beli: Math.round(d.beli * rnd(0.8, 1.3)) }); e.hitBy.clear();
}
function respawn(r, e) {
  const d = D[e.key]; e.lv = Math.round(rnd(d.lv[0], d.lv[1])); e.maxHp = Math.round(d.hp * (1 + e.lv * 0.02)); e.hp = e.maxHp; e.dead = false; e.owner = null;
  bcast(r, 'ENEMY_RESPAWN', { id: e.id, lv: e.lv, maxHp: e.maxHp });
}
setInterval(() => {                                   // relógio do mundo: respawn, ondas, HP agrupado, donos
  const now = Date.now();
  for (const r of rooms.values()) {
    const hp = [];
    for (const e of r.world) {
      if (e.dirty) { e.dirty = false; hp.push([e.id, e.hp]); }
      if (e.dead && e.key !== 'bandit' && now - e.deadAt >= D[e.key].resp * 1000) respawn(r, e);
    }
    const band = r.world.slice(0, 3); if (band.every(e => e.dead) && now - Math.max(...band.map(e => e.deadAt)) >= 10000) band.forEach(e => respawn(r, e));
    if (hp.length) bcast(r, 'ENEMY_HP', { l: hp });
    electOwners(r);
  }
  for (const [id, s] of sessions) if (!s.ws && now - s.lastSeen > GRACE_MS) { leaveRoom(s, 'timeout'); sessions.delete(id); byToken.delete(s.token); }
  for (const [k, f] of fails) if (now - f.t > 60000) fails.delete(k);
}, 500);

/* ---------- Mensagens ---------- */
function onText(ws, text) {
  const now = Date.now(); if (now - ws.win > 1000) { ws.win = now; ws.cnt = 0; } if (++ws.cnt > 80) return;
  let m; try { m = JSON.parse(text); } catch (e) { return; } if (!m || typeof m.type !== 'string') return; const d = m.data || {}, s = ws.sess;
  if (m.type === 'HELLO') {
    let ss = d.token && byToken.get(String(d.token)), resumed = false;
    if (ss) { resumed = true; if (ss.ws && ss.ws !== ws) { ss.ws.sess = null; ss.ws.socket.destroy(); } }
    else { ss = { id: rid(4), token: rid(16), room: null, state: null, bucket: DMG_BUCKET, bt: now }; sessions.set(ss.id, ss); byToken.set(ss.token, ss); }
    ss.ws = ws; ws.sess = ss; ss.nick = clean(d.nick, 16) || 'Pirata'; ss.lastSeen = now; ss.ip = ws.ip;
    wsSend(ws, { type: 'WELCOME', v: 1, data: { id: ss.id, token: ss.token, resumed: resumed && !!ss.room } });
    if (resumed && ss.room) { wsSend(ws, { type: 'ROOM_JOINED', v: 1, data: { room: view(ss.room), you: ss.id, world: worldView(ss.room) } }); bcast(ss.room, 'PLAYER_JOINED', { id: ss.id, nick: ss.nick }, ss.id); }
    return;
  }
  if (!s) return; s.lastSeen = now;
  switch (m.type) {
    case 'PING': wsSend(ws, { type: 'PONG', v: 1, data: { t: d.t } }); break;
    case 'CREATE_ROOM': {
      const name = clean(d.name, 20), pass = String(d.pass == null ? '' : d.pass).slice(0, 32);
      if (name.length < 3) return err(s, 'BAD_NAME', 'O nome da sala precisa ter de 3 a 20 caracteres.');
      if (pass.length < 4) return err(s, 'BAD_PASS', 'A senha precisa ter pelo menos 4 caracteres.');
      if (rooms.has(name.toLowerCase())) return err(s, 'NAME_TAKEN', 'Já existe uma sala com esse nome. Escolha outro.');
      if (rooms.size >= 200) return err(s, 'BUSY', 'Servidor cheio. Tente mais tarde.');
      if (s.room) leaveRoom(s, 'left');
      const salt = rid(8), r = { key: name.toLowerCase(), name, salt, hash: hashPass(pass, salt), players: new Map(), host: null, world: newWorld() };
      rooms.set(r.key, r); enter(s, r); break;
    }
    case 'JOIN_ROOM': {
      const name = clean(d.name, 20), pass = String(d.pass == null ? '' : d.pass).slice(0, 32), r = rooms.get(name.toLowerCase());
      const fk = s.ip + '|' + name.toLowerCase(), f = fails.get(fk) || { n: 0, t: now };
      if (f.n >= 5 && now - f.t < 60000) return err(s, 'TOO_MANY', 'Muitas tentativas erradas. Aguarde 1 minuto.');
      if (!r) return err(s, 'ROOM_NOT_FOUND', 'Sala não encontrada. Confira o nome.');
      if (!crypto.timingSafeEqual(hashPass(pass, r.salt), r.hash)) { fails.set(fk, { n: f.n + 1, t: now }); return err(s, 'WRONG_PASSWORD', 'Senha incorreta.'); }
      if (s.room === r) return wsSend(ws, { type: 'ROOM_JOINED', v: 1, data: { room: view(r), you: s.id, world: worldView(r) } });
      if (r.players.size >= MAX_PLAYERS) return err(s, 'ROOM_FULL', 'A sala está cheia (' + MAX_PLAYERS + ' jogadores).');
      fails.delete(fk); if (s.room) leaveRoom(s, 'left'); enter(s, r); break;
    }
    case 'LEAVE_ROOM': if (s.room) { leaveRoom(s, 'left'); wsSend(ws, { type: 'ROOM_LEFT', v: 1, data: {} }); } break;
    case 'CHAT_MESSAGE': if (s.room) { const t = clean(d.text, 200); if (t) bcast(s.room, 'CHAT_MESSAGE', { nick: s.nick, text: t }); } break;
    case 'PLAYER_STATE': {
      const st = d.s; if (!s.room || !st || !fin(st.x, st.y, st.z, st.f) || Math.abs(st.x) > 5000 || Math.abs(st.z) > 5000) break;
      if (now - (s.ls || 0) < 40) break; s.ls = now; s.state = st; bcast(s.room, 'PLAYER_STATE', { id: s.id, s: st }, s.id); break;
    }
    case 'BOAT_STATE': if (s.room && fin(d.x, d.z)) bcast(s.room, 'BOAT_STATE', { owner: s.id, x: d.x, z: d.z, r: d.r }, s.id); break;
    case 'ENEMY_POS': {                               // só o dono do inimigo pode movê-lo
      if (!s.room || !Array.isArray(d.l)) break; const out = [];
      for (const it of d.l.slice(0, 28)) { const e = s.room.world[it[0] | 0]; if (!e || e.dead || !fin(it[1], it[2], it[3]) || (e.owner !== s.id && e.x != null)) continue; e.x = it[1]; e.z = it[2]; out.push(it.slice(0, 6)); }
      if (out.length) bcast(s.room, 'ENEMY_POS', { l: out }, s.id); break;
    }
    case 'ENEMY_ATK': { const e = s.room && s.room.world[d.id | 0]; if (e && e.owner === s.id && !e.dead) bcast(s.room, 'ENEMY_ATK', { id: e.id }, s.id); break; }
    case 'HIT': {                                     // pedido de dano: o servidor decide
      const r = s.room, e = r && r.world[d.id | 0], dmg = Math.round(+d.dmg);
      if (!e || e.dead || !(dmg > 0)) break;
      s.bucket = Math.min(DMG_BUCKET, s.bucket + (now - s.bt) / 1000 * DMG_REFILL); s.bt = now;
      const use = Math.min(dmg, e.maxHp); if (use > s.bucket) break;
      if (e.x != null && s.state && Math.hypot(s.state.x - e.x, s.state.z - e.z) > HIT_RANGE) break;
      s.bucket -= use; e.hp = Math.max(0, e.hp - use); e.hitBy.add(s.id); e.dirty = true;
      if (e.hp <= 0) killEnemy(r, e); break;
    }
  }
}
function onClose(ws) {
  ws.dead = true; const s = ws.sess; if (!s || s.ws !== ws) return; s.ws = null; s.lastSeen = Date.now();
  if (s.room) bcast(s.room, 'PLAYER_LEFT', { id: s.id, reason: 'disconnected' }, s.id);   // some da tela; volta se reconectar em 60 s
}

const server = http.createServer((req, res) => {
  if (req.url.startsWith('/health')) { res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*' });
    return res.end(JSON.stringify({ ok: true, rooms: rooms.size, players: [...sessions.values()].filter(s => s.ws).length })); }
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' }); res.end('Servidor de Punhos do Amanhã no ar.');
});
server.on('upgrade', (req, socket) => {
  const key = req.headers['sec-websocket-key']; if (!key || (req.headers.upgrade || '').toLowerCase() !== 'websocket') return socket.destroy();
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' +
    crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64') + '\r\n\r\n');
  const ip = String(req.headers['x-forwarded-for'] || socket.remoteAddress || '').split(',')[0].trim();
  const ws = { socket, buf: Buffer.alloc(0), alive: true, dead: false, sess: null, ip, win: 0, cnt: 0 };
  socket.on('data', c => parse(ws, c)); socket.on('close', () => onClose(ws)); socket.on('error', () => {});
  ws.iv = setInterval(() => { if (!ws.alive) return socket.destroy(); ws.alive = false; if (socket.writable) socket.write(frame(9, '')); }, 25000);
  socket.on('close', () => clearInterval(ws.iv));
});
if (require.main === module) server.listen(PORT, () => console.log('Servidor online na porta ' + PORT));
module.exports = { server, rooms };
