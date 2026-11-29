'use strict';
/* Servidor do modo online de "Fish Fish Fruits" — Node 18+, SEM dependências (sem npm install).
   Rodar:  node server.js        (porta: variável PORT, padrão 8080)
   Verificar: abrir http://SEU-ENDERECO/health no navegador -> {"ok":true,...}
   Autoridade do servidor: vida/morte/respawn de inimigos e chefes, dano aceito (com limites),
   XP e Beli (uma única vez por morte) e o EVENTO SECRETO "João Lucas" (ativação única, fases,
   vida do chefe, zumbis, ataques, sorteio de 80% e entrega coletiva da Dark Blade).
   Movimento dos inimigos: calculado pelo jogador mais próximo (o "dono" do inimigo) e retransmitido;
   o servidor valida e escolhe o dono. */
const http = require('http'), crypto = require('crypto');
const PORT = +process.env.PORT || 8080, MAX_PLAYERS = 8, GRACE_MS = 60000;
const DMG_BUCKET = 30000, DMG_REFILL = 8000, HIT_RANGE = 95;     // limites anti-trapaça (ajustáveis)

/* Evento secreto João Lucas (tempos em ms). EGG_BOSS_HP (variável de ambiente) muda a vida base do chefe. */
const EGG = { cx: 1500, cz: 600, loadMs: 7000, cineMs: 14500, transformMs: 4500, cooldownMs: 30000,
  bossHp: +process.env.EGG_BOSS_HP || 4000, winChance: 0.8, zombieHp: 60, bossRange: 130, zombieRange: 110 };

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
const norm = s => String(s == null ? '' : s).normalize('NFD').replace(/[̀-ͯ]/g, '').toLowerCase().replace(/\s+/g, ' ');
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

const sessions = new Map(), byToken = new Map(), rooms = new Map(), fails = new Map();
let eggCounter = 0;

/* ---------- Validação do estado do jogador (ignora lixo / valores absurdos) ---------- */
const FORMS = ['normal', 'gear2', 'gear3', 'gear4', 'gear5'], MODES = ['normal', 'dragon', 'human'];
function cleanState(st) {
  if (!st || typeof st !== 'object' || !fin(st.x, st.y, st.z, st.f)) return null;
  if (Math.abs(st.x) > 5000 || Math.abs(st.z) > 5000 || Math.abs(st.y) > 2000 || Math.abs(st.f) > 1000) return null;
  const n = (v, a, b) => { v = +v; return Number.isFinite(v) ? clamp(v, a, b) : 0; }, r2 = v => Math.round(v * 100) / 100;
  return { x: r2(st.x), y: r2(st.y), z: r2(st.z), f: Math.round(st.f * 1000) / 1000,
    fm: FORMS.includes(st.fm) ? st.fm : 'normal', md: MODES.includes(st.md) ? st.md : 'normal', tm: clean(st.tm, 12),
    hp: Math.round(n(st.hp, 0, 1e9)), dd: st.dd ? 1 : 0, fl: st.fl ? 1 : 0, bt: st.bt ? 1 : 0,
    an: /^[\w-]{0,24}$/.test(String(st.an || '')) ? String(st.an || '') : '', ac: Math.round(n(st.ac, 0, 1e9)), ad: n(st.ad, 0, 60) };
}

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
  eggCatchUp(r, s);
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

/* ---------- Limite de dano por jogador (anti-trapaça) ---------- */
function spend(s, use, now) {
  s.bucket = Math.min(DMG_BUCKET, s.bucket + (now - s.bt) / 1000 * DMG_REFILL); s.bt = now;
  if (use > s.bucket) return false; s.bucket -= use; return true;
}

/* ================= EVENTO SECRETO: JOÃO LUCAS DOS COCOS LENDÁRIOS =================
   Estados: load -> cine -> fight1 -> transform -> fight2 -> over (-> libera de novo após o cooldown).
   Só UM evento por sala ao mesmo tempo (r.egg). Tudo é decidido aqui; os clientes só mostram. */
const BOSS_POS = { x: EGG.cx, z: EGG.cz + 25 };
const liveOf = r => [...r.players.values()].filter(p => p.state && !p.state.dd && Math.hypot(p.state.x - EGG.cx, p.state.z - BOSS_POS.z) < 150);
const avgHp = list => list.length ? list.reduce((a, p) => a + (p.state.hp || 150), 0) / list.length : 150;
const spawnFor = (i, n) => ({ x: +(EGG.cx + (i - (n - 1) / 2) * 7).toFixed(1), z: EGG.cz - 45 });
function eggStart(r, s, phrase) {
  if (!/joao lucas/.test(norm(clean(phrase, 60)))) return;                    // frase inválida: ignora em silêncio
  if (r.egg) return err(s, 'EGG_BUSY', r.egg.state === 'over' ? 'Aguarde alguns segundos para repetir o evento.' : 'O evento secreto já está em andamento nesta sala.');
  const ids = [...r.players.keys()], n = ids.length, max = Math.round(EGG.bossHp * (1 + 0.5 * (n - 1)));
  const g = r.egg = { id: ++eggCounter, state: 'load', t: Date.now(), max, hp: max, dirty: false, lastHp: 0, part: new Set(ids),
    zs: new Map(), zid: 0, atk: 0, zsp: 0, lastZ: 0, lastTick: Date.now() };
  bcast(r, 'EGG_START', { id: g.id, cx: EGG.cx, cz: EGG.cz, loadMs: EGG.loadMs, spawns: ids.map((id, i) => Object.assign({ id }, spawnFor(i, n))) });
}
function eggCatchUp(r, s) {                          // quem entra no meio do evento também participa
  const g = r.egg; if (!g || g.state === 'over' || g.part.has(s.id)) return;
  const now = Date.now(), loadMs = g.state === 'load' ? Math.max(2500, g.t + EGG.loadMs - now) : 2500;
  g.part.add(s.id); wsSend(s.ws, { type: 'EGG_START', v: 1, data: { id: g.id, cx: EGG.cx, cz: EGG.cz, loadMs, spawns: [Object.assign({ id: s.id }, spawnFor(0, 1))] } });
  if (g.state === 'load') return;                    // o BOSS_CINE geral ainda vai chegar
  setTimeout(() => {
    if (s.room !== r || r.egg !== g || !s.ws || g.state === 'over') return;
    const send = (type, data) => wsSend(s.ws, { type, v: 1, data });
    send('BOSS_CINE', { id: g.id, max: g.max, ms: 0 });
    if (g.state === 'cine') return;                  // BOSS_FIGHT geral vem depois
    send('BOSS_FIGHT', { hp: g.hp, max: g.max }); send('BOSS_HP', { phase: g.state === 'fight2' ? 2 : 1, hp: g.hp, max: g.max });
    if (g.state === 'fight2') send('BOSS_PHASE', { hp: g.hp, max: g.max });
    if (g.state === 'transform') send('BOSS_TRANSFORM', { ms: Math.max(500, g.t + EGG.transformMs - Date.now()) });
  }, loadMs + 300);
}
function eggDefeat(r, g, now) {
  g.state = 'over'; g.t = now; g.zs.clear();
  const win = Math.random() < EGG.winChance, to = win ? [...g.part].filter(id => r.players.has(id)) : [];
  bcast(r, 'BOSS_DEFEATED', { win, to, rid: rid(6) });                      // rid único: ninguém recebe duas vezes a mesma batalha
}
function eggTick(r, g, now) {
  const dt = Math.min(0.5, (now - g.lastTick) / 1000); g.lastTick = now;
  switch (g.state) {
    case 'load': if (now >= g.t + EGG.loadMs) { g.state = 'cine'; g.t = now; bcast(r, 'BOSS_CINE', { id: g.id, max: g.max, ms: EGG.cineMs }); } return;
    case 'cine': if (now >= g.t + EGG.cineMs) { g.state = 'fight1'; g.t = now; g.atk = now + 2500; g.zsp = now + 1500; bcast(r, 'BOSS_FIGHT', { hp: g.hp, max: g.max }); } return;
    case 'transform': if (now >= g.t + EGG.transformMs) { g.state = 'fight2'; g.t = now; g.atk = now + 2000; g.zsp = now + 1000; bcast(r, 'BOSS_PHASE', { hp: g.hp, max: g.max }); } return;
    case 'over': if (now >= g.t + EGG.cooldownMs) r.egg = null; return;
  }
  const f2 = g.state === 'fight2', live = liveOf(r), hpAvg = avgHp(live);
  if (g.dirty && now - g.lastHp >= 200) { g.dirty = false; g.lastHp = now; bcast(r, 'BOSS_HP', { phase: f2 ? 2 : 1, hp: g.hp, max: g.max }); }
  if (live.length && now >= g.atk) {                                         // ataques do chefe: cocos (fase 1) / cogumelos (fase 2)
    g.atk = now + (f2 ? 2600 : 3200);
    const targets = live.slice().sort(() => Math.random() - 0.5).slice(0, Math.min(3, Math.ceil(live.length / 2)));
    for (const p of targets) bcast(r, 'BOSS_ATTACK', { kind: f2 ? 'cogumelo' : 'coco', x: +(p.state.x + rnd(-3, 3)).toFixed(1), z: +(p.state.z + rnd(-3, 3)).toFixed(1),
      rad: f2 ? 8 : 6, warn: f2 ? 1600 : 1800, dmg: clamp(Math.round(hpAvg * (f2 ? 0.18 : 0.12)), 20, 2500) });
  }
  if (live.length && g.zs.size < Math.min(14, 3 + 2 * r.players.size) && now >= g.zsp) {   // zumbis
    g.zsp = now + (f2 ? 2500 : 3500); const a = rnd(0, 6.283), d = rnd(55, 70), id = ++g.zid;
    g.zs.set(id, { id, x: BOSS_POS.x + Math.cos(a) * d, z: BOSS_POS.z + Math.sin(a) * d, hp: EGG.zombieHp, cd: now + 1500 });
  }
  for (const z of g.zs.values()) {
    let tgt = null, bd = 1e9; for (const p of live) { const d = Math.hypot(p.state.x - z.x, p.state.z - z.z); if (d < bd) { bd = d; tgt = p; } }
    if (!tgt) continue;
    if (bd > 2.5) { const k = Math.min(bd - 2.5, 6 * dt) / bd; z.x += (tgt.state.x - z.x) * k; z.z += (tgt.state.z - z.z) * k; }
    if (bd < 3.5 && now >= z.cd) { z.cd = now + 1500; bcast(r, 'ZOMBIE_ATK', { id: z.id, target: tgt.id, dmg: clamp(Math.round(hpAvg * 0.04), 8, 600) }); }
  }
  if (g.zs.size && now - g.lastZ >= 200) { g.lastZ = now; bcast(r, 'ZOMBIES', { l: [...g.zs.values()].map(z => [z.id, +z.x.toFixed(1), +z.z.toFixed(1), z.hp]) }); }
}
setInterval(() => { const now = Date.now(); for (const r of rooms.values()) if (r.egg) eggTick(r, r.egg, now); }, 100);

function hitBoss(s, d, now) {
  const r = s.room, g = r && r.egg; if (!g || (g.state !== 'fight1' && g.state !== 'fight2') || +d.id !== 0) return;
  const dmg = Math.round(+d.dmg); if (!(dmg > 0)) return;
  if (s.state && Math.hypot(s.state.x - BOSS_POS.x, s.state.z - BOSS_POS.z) > EGG.bossRange) return;
  const use = Math.min(dmg, Math.ceil(g.max * 0.1)); if (!spend(s, use, now)) return;
  g.hp = Math.max(0, g.hp - use); g.dirty = true;
  if (g.state === 'fight1' && g.hp <= Math.ceil(g.max / 2)) {
    g.hp = Math.ceil(g.max / 2); g.state = 'transform'; g.t = now; g.dirty = false;
    bcast(r, 'BOSS_HP', { phase: 1, hp: g.hp, max: g.max }); bcast(r, 'BOSS_TRANSFORM', { ms: EGG.transformMs });
  } else if (g.state === 'fight2' && g.hp <= 0) { g.dirty = false; bcast(r, 'BOSS_HP', { phase: 2, hp: 0, max: g.max }); eggDefeat(r, g, now); }
}
function hitZombie(s, d, now) {
  const r = s.room, g = r && r.egg; if (!g || (g.state !== 'fight1' && g.state !== 'fight2')) return;
  const z = g.zs.get(d.id | 0), dmg = Math.round(+d.dmg); if (!z || !(dmg > 0)) return;
  if (s.state && Math.hypot(s.state.x - z.x, s.state.z - z.z) > EGG.zombieRange) return;
  const use = Math.min(dmg, EGG.zombieHp); if (!spend(s, use, now)) return;
  z.hp -= use; if (z.hp <= 0) { g.zs.delete(z.id); bcast(r, 'ZOMBIE_DEAD', { id: z.id }); }
}

/* ---------- Mensagens ---------- */
function onText(ws, text) {
  const now = Date.now(); if (now - ws.win > 1000) { ws.win = now; ws.cnt = 0; } if (++ws.cnt > 80) return;
  let m; try { m = JSON.parse(text); } catch (e) { return; } if (!m || typeof m.type !== 'string') return; const d = (m.data && typeof m.data === 'object') ? m.data : {}, s = ws.sess;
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
      const salt = rid(8), r = { key: name.toLowerCase(), name, salt, hash: hashPass(pass, salt), players: new Map(), host: null, world: newWorld(), egg: null };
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
    case 'CHAT_MESSAGE': if (s.room) { const t = clean(d.text, 200); if (t && now - (s.lc || 0) > 400) { s.lc = now; bcast(s.room, 'CHAT_MESSAGE', { nick: s.nick, text: t }); } } break;
    case 'PLAYER_STATE': {
      const st = s.room && cleanState(d.s); if (!st) break;
      if (now - (s.ls || 0) < 40) break; s.ls = now; s.state = st; bcast(s.room, 'PLAYER_STATE', { id: s.id, s: st }, s.id); break;
    }
    case 'BOAT_STATE': if (s.room && fin(d.x, d.z) && Math.abs(d.x) < 5000 && Math.abs(d.z) < 5000) bcast(s.room, 'BOAT_STATE', { owner: s.id, x: d.x, z: d.z, r: Number.isFinite(d.r) ? d.r : 0 }, s.id); break;
    case 'ENEMY_POS': {                               // só o dono do inimigo pode movê-lo
      if (!s.room || !Array.isArray(d.l)) break; const out = [];
      for (const it of d.l.slice(0, 28)) { if (!Array.isArray(it)) continue; const e = s.room.world[it[0] | 0]; if (!e || e.dead || !fin(it[1], it[2], it[3]) || Math.abs(it[1]) > 5000
