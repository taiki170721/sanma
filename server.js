// 索子三麻サーバー（Node.js 18以上、追加パッケージ不要）
const http = require('http'), fs = require('fs'), path = require('path');
const PORT = process.env.PORT || 3000, CPU = 'cpu', cmp = (a, b) => a - b;
const rooms = {};

// ---------- 牌の判定 ----------
function ok(c) {
  let i = 1; while (i < 10 && !c[i]) i++; if (i > 9) return true;
  if (c[i] >= 3) { c[i] -= 3; const r = ok(c); c[i] += 3; if (r) return true; }
  if (i <= 7 && c[i + 1] > 0 && c[i + 2] > 0) { c[i]--; c[i + 1]--; c[i + 2]--; const r = ok(c); c[i]++; c[i + 1]++; c[i + 2]++; if (r) return true; }
  return false;
}
function win(h) {
  if (h.length % 3 !== 2) return false;
  const c = Array(10).fill(0); h.forEach(t => c[t]++);
  if (h.length === 14) { let n = 0, bad = false; for (let i = 1; i <= 9; i++) { if (c[i] === 2) n++; else if (c[i]) bad = true; } if (n === 7 && !bad) return true; } // 七対子
  for (let p = 1; p <= 9; p++) if (c[p] >= 2) { c[p] -= 2; const r = ok(c); c[p] += 2; if (r) return true; }
  return false;
}
const tenpai = h => { for (let t = 1; t <= 9; t++) if (win(h.concat(t))) return true; return false; };
const without = (h, t) => { const g = h.slice(); g.splice(g.indexOf(t), 1); return g; };
function pick(h) {
  const c = Array(12).fill(0); h.forEach(t => c[t + 1]++); let b = 1e9, bt = h[0];
  h.forEach(t => { const s = c[t + 1] * 2 + c[t] + c[t + 2] + (c[t - 1] || 0) * .5 + (c[t + 3] || 0) * .5 + Math.random() * .4; if (s < b) { b = s; bt = t; } });
  return bt;
}
const cnt = (arr, t) => arr.filter(x => x === t).length;

// ---------- 部屋 ----------
function Room(id) {
  const R = { id, cl: new Map(), toks: [], names: {}, t: Date.now() };
  let S = null, W = [], timer = null, claims = {};
  const nm = s => R.names[S.seats[s]] || (S.seats[s] === CPU ? 'CPU' + (s + 1) : '席' + (s + 1));
  const canR = s => !S.riichi[s] && !S.melds[s].length && S.pts[s] >= 1000;

  function view(tok) {
    if (!S) return { lobby: 1, n: R.toks.length, host: R.toks[0] === tok, joined: R.toks.includes(tok), names: R.toks.map((t, i) => R.names[t] || '席' + (i + 1)) };
    const me = S.seats.indexOf(tok), end = S.phase === 'end' || S.phase === 'over';
    const v = { honba: S.honba, names: S.seats.map((_, i) => nm(i)), me, seats: S.seats.map(s => s === CPU ? 1 : 0), pts: S.pts, k: S.k, dealer: S.dealer, melds: S.melds, disc: S.disc, riichi: S.riichi, pot: S.pot, ind: S.ind, turn: S.turn, phase: S.phase, last: S.last, wait: S.wait, msg: S.msg, res: S.res, wallN: S.wallN, host: R.toks[0] === tok };
    v.hands = S.hands.map((h, i) => (i === me || end) ? h : h.length);
    if (S.showUra) v.ura = S.ura;
    if (me >= 0 && S.phase === 'discard' && S.turn === me && canR(me)) {
      const h = S.hands[me]; v.rt = [...new Set(h)].filter(t => tenpai(without(h, t)));
    }
    return v;
  }
  R.pub = () => { R.t = Date.now(); R.cl.forEach((c, tok) => c.res.write('data: ' + JSON.stringify(view(tok)) + '\n\n')); };
  R.join = tok => { if (!S && !R.toks.includes(tok) && R.toks.length < 3) R.toks.push(tok); };
  R.leave = tok => { if (!S) R.toks = R.toks.filter(x => x !== tok); };

  function startGame() {
    const seats = R.toks.slice(0, 3); while (seats.length < 3) seats.push(CPU);
    S = { seats, pts: [35000, 35000, 35000], k: 0, pot: 0, honba: 0 }; startKyoku();
  }
  function startKyoku() {
    W = []; for (let t = 1; t <= 9; t++) for (let i = 0; i < 12; i++) W.push(t);
    for (let i = W.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [W[i], W[j]] = [W[j], W[i]]; }
    S.ind = W.pop(); S.ura = W.pop(); S.showUra = false;
    S.dealer = S.k % 3; S.hands = [0, 1, 2].map(() => W.splice(0, 13).sort(cmp));
    S.melds = [[], [], []]; S.disc = [[], [], []]; S.riichi = [false, false, false];
    S.res = ''; S.wait = []; S.last = null; S.turn = S.dealer; S.msg = `東${S.k + 1}局${S.honba ? '　' + S.honba + '本場' : ''}　親は${nm(S.dealer)}`; S.ippatsu = [false, false, false]; S.called = false;
    drawFor();
  }
  function drawFor() {
    if (W.length <= 12) { S.phase = 'end'; S.res = '流局（牌が尽きました）'; S.msg = ''; S.wallN = 0; R.pub(); setTimeout(() => next(true), 5000); return; }
    S.hands[S.turn].push(W.pop()); S.wallN = W.length - 12; S.phase = 'discard'; R.pub();
    if (S.seats[S.turn] === CPU) setTimeout(cpuTurn, 900);
  }
  function cpuTurn() {
    if (S.phase !== 'discard' || S.seats[S.turn] !== CPU) return;
    const s = S.turn, h = S.hands[s];
    if (win(h)) return doWin(s, 'tsumo');
    if (S.riichi[s]) return discard(s, h[h.length - 1]);
    if (canR(s) && Math.random() < .6) {
      const c = [...new Set(h)].filter(t => tenpai(without(h, t)));
      if (c.length) return discard(s, c[Math.floor(Math.random() * c.length)], true);
    }
    discard(s, pick(h));
  }
  function discard(seat, t, rii) {
    if (S.phase !== 'discard' || S.turn !== seat) return;
    const h = S.hands[seat], i = h.indexOf(t); if (i < 0) return;
    if (S.riichi[seat] && h[h.length - 1] !== t) return;
    if (rii && !(canR(seat) && tenpai(without(h, t)))) return;
    S.ippatsu[seat] = false;
    h.splice(i, 1); h.sort(cmp); S.disc[seat].push(t); S.last = { t, from: seat }; S.phase = 'claim'; claims = {}; S.wait = [];
    if (rii) { S.riichi[seat] = true; S.ippatsu[seat] = true; S.pts[seat] -= 1000; S.pot += 1000; }
    for (let s = 0; s < 3; s++) {
      if (s === seat) continue;
      if (S.seats[s] === CPU) { if (win(S.hands[s].concat(t))) return doWin(s, 'ron'); claims[s] = 'pass'; }
      else { const hh = S.hands[s]; if ((win(hh.concat(t)) || (!S.riichi[s] && cnt(hh, t) >= 2)) && R.cl.has(S.seats[s])) S.wait.push(s); else claims[s] = 'pass'; }
    }
    S.msg = `${nm(seat)}が${rii ? 'リーチ！' : ''}${t}索を切りました`;
    if (!S.wait.length) { R.pub(); setTimeout(resolve, 400); return; }
    R.pub();
  }
  function claimAct(seat, a) {
    if (S.phase !== 'claim' || !S.wait.includes(seat)) return;
    if (a === 'pon' && (S.riichi[seat] || cnt(S.hands[seat], S.last.t) < 2)) return;
    claims[seat] = a; S.wait = S.wait.filter(s => s !== seat);
    if (!S.wait.length) { clearTimeout(timer); resolve(); } else R.pub();
  }
  function resolve() {
    if (S.phase !== 'claim') return; const { t, from } = S.last;
    for (let k = 1; k < 3; k++) {
      const s = (from + k) % 3;
      if (claims[s] === 'pon') {
        const h = S.hands[s]; for (let n = 0; n < 2; n++) h.splice(h.indexOf(t), 1);
        S.melds[s].push(t); S.disc[from].pop(); S.turn = s; S.phase = 'discard'; S.wait = []; S.called = true; S.ippatsu = [false, false, false]; S.msg = `${nm(s)}がポン`; R.pub(); return;
      }
    }
    S.turn = (from + 1) % 3; S.wait = []; drawFor();
  }
  function winPress(seat) {
    if (S.phase === 'discard' && S.turn === seat && win(S.hands[seat])) doWin(seat, 'tsumo');
    else if (S.phase === 'claim' && S.last.from !== seat && win(S.hands[seat].concat(S.last.t))) doWin(seat, 'ron');
    else if (S.phase === 'discard' || S.phase === 'claim') chombo(seat);
  }
  function doWin(seat, kind) {
    clearTimeout(timer);
    if (kind === 'ron') S.hands[seat].push(S.last.t);
    const menzen = !S.melds[seat].length, hand = S.hands[seat], all = hand.concat(...S.melds[seat].map(t => [t, t, t]));
    const c = Array(10).fill(0); hand.forEach(t => c[t]++);
    const wt = hand[hand.length - 1], ym = [];
    if (all.every(t => [2, 3, 4, 6, 8].includes(t))) ym.push(['緑一色', 1]);
    if (all.every(t => t === 1 || t === 9)) ym.push(['清老頭', 1]);
    if (menzen && c[1] >= 3 && c[9] >= 3 && [2, 3, 4, 5, 6, 7, 8].every(i => c[i] >= 1)) {
      const b = c.slice(); b[wt]--; const pure = b[1] === 3 && b[9] === 3 && [2, 3, 4, 5, 6, 7, 8].every(i => b[i] === 1);
      ym.push(pure ? ['純正九蓮宝燈', 2] : ['九蓮宝燈', 1]);
    }
    if (menzen) {
      let n3 = 0, n2 = 0, bad = false;
      for (let i = 1; i <= 9; i++) { if (c[i] === 3) n3++; else if (c[i] === 2) n2++; else if (c[i]) bad = true; }
      if (!bad && n3 === 4 && n2 === 1) { if (c[wt] === 2) ym.push(['四暗刻単騎', 2]); else if (kind === 'tsumo') ym.push(['四暗刻', 1]); }
    }
    if (kind === 'tsumo' && !S.called) {
      if (seat === S.dealer && S.disc.every(d => !d.length)) ym.push(['天和', 1]);
      else if (seat !== S.dealer && !S.disc[seat].length) ym.push(['地和', 1]);
    }
    const parts = []; let han = 0, base;
    if (ym.length) {
      const m = ym.reduce((x, y) => x + y[1], 0); base = 32000 * m; han = 13 * m;
      ym.forEach(y => parts.push(y[0] + (y[1] > 1 ? '（ダブル役満）' : '（役満）')));
    } else {
      const dora = cnt(all, S.ind % 9 + 1), ura = S.riichi[seat] ? cnt(all, S.ura % 9 + 1) : 0;
      parts.push(menzen ? '清一色 6翻' : '清一色（副露）5翻'); han = menzen ? 6 : 5;
      if (menzen && hand.length === 14 && c.every(x => x === 0 || x === 2)) { han += 2; parts.push('七対子 2翻'); }
      if (S.riichi[seat]) { han++; parts.push('リーチ 1翻'); }
      if (S.riichi[seat] && S.ippatsu[seat]) { han++; parts.push('一発 1翻'); }
      if (kind === 'tsumo' && menzen) { han++; parts.push('門前ツモ 1翻'); }
      if (dora) { han += dora; parts.push(`ドラ ${dora}翻`); }
      if (ura) { han += ura; parts.push(`裏ドラ ${ura}翻`); }
      base = han >= 13 ? 32000 : han >= 11 ? 24000 : han >= 8 ? 16000 : han >= 6 ? 12000 : 8000;
    }
    if (seat === S.dealer) base *= 1.5;
    const bonus = S.honba * 200, ren = seat === S.dealer;
    if (kind === 'ron') S.pts[S.last.from] -= base + bonus; else for (let o = 0; o < 3; o++) if (o !== seat) S.pts[o] -= (base + bonus) / 2;
    S.pts[seat] += base + bonus + S.pot; const potGot = S.pot; S.pot = 0;
    S.showUra = S.riichi[seat]; S.phase = 'end'; S.wait = [];
    S.res = `${nm(seat)}の${kind === 'ron' ? 'ロン' : 'ツモ'}和了　${parts.join('、')}　${ym.length ? '' : `合計${han}翻　`}${base}点${bonus ? `＋${S.honba}本場${bonus}点` : ''}${ren ? '　親の連荘' : ''}${potGot ? `（供託${potGot}点を獲得）` : ''}`;
    if (ren) S.honba++; else S.honba = 0;
    R.pub(); setTimeout(() => next(!ren), 8000);
  }
  function chombo(seat) {
    clearTimeout(timer); const d = seat === S.dealer;
    for (let o = 0; o < 3; o++) if (o !== seat) { const g = d ? 24000 : 16000; S.pts[o] += g; S.pts[seat] -= g; }
    S.phase = 'end'; S.wait = [];
    S.res = `${nm(seat)}がチョンボ！役満罰符（${d ? 48000 : 32000}点）　この局をやり直します`;
    R.pub(); setTimeout(() => next(false), 7000);
  }
  function next(adv) { if (adv) S.k++; if (S.k >= 3) { S.phase = 'over'; S.res = ''; R.pub(); return; } startKyoku(); }

  R.handle = (tok, a) => {
    if (!a || typeof a !== 'object') return;
    if (a.a === 'start') { if (R.toks[0] === tok && (!S || S.phase === 'over')) startGame(); return; }
    if (a.a === 'name') {
      const n = String(a.n || '').replace(/[\u0000-\u001f<>&"'`]/g, '').trim().slice(0, 12);
      if (!n) delete R.names[tok]; else if (R.names[tok] !== undefined || Object.keys(R.names).length < 30) R.names[tok] = n;
      R.pub(); return;
    }
    if (!S) return; const s = S.seats.indexOf(tok); if (s < 0) return;
    if (a.a === 'd') discard(s, +a.t, !!a.r);
    else if (a.a === 'pon' || a.a === 'pass') claimAct(s, a.a);
    else if (a.a === 'win') winPress(s);
  };
  R.drop = tok => { if (!S || S.phase !== 'claim') return; const s = S.seats.indexOf(tok); if (s >= 0 && S.wait.includes(s)) claimAct(s, 'pass'); };
  return R;
}

// ---------- HTTP ----------
const clean = (s, n) => String(s || '').replace(/[^a-z0-9]/g, '').slice(0, n);
http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x'), p = u.pathname;
  if (p === '/events') {
    const id = clean(u.searchParams.get('room'), 20), tok = clean(u.searchParams.get('tok'), 40);
    if (!id || !tok) { res.writeHead(400); return res.end(); }
    const R = rooms[id] || (rooms[id] = Room(id));
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
    R.join(tok); R.cl.set(tok, { res }); R.pub();
    req.on('close', () => { const c = R.cl.get(tok); if (c && c.res === res) { R.cl.delete(tok); R.leave(tok); R.drop(tok); R.pub(); } });
  } else if (p === '/act' && req.method === 'POST') {
    let b = ''; req.on('data', d => { b += d; if (b.length > 1000) req.destroy(); });
    req.on('end', () => {
      try { const j = JSON.parse(b), R = rooms[clean(j.room, 20)]; if (R) R.handle(clean(j.tok, 40), j.a); } catch (e) { }
      res.writeHead(204); res.end();
    });
  } else if (p === '/' || p === '/index.html') {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    res.end(fs.readFileSync(path.join(__dirname, 'public', 'index.html')));
  } else { res.writeHead(404); res.end(); }
}).listen(PORT, () => console.log('listening on ' + PORT));

setInterval(() => {
  const now = Date.now();
  for (const id in rooms) {
    const R = rooms[id];
    R.cl.forEach(c => c.res.write(':\n\n'));
    if (!R.cl.size && now - R.t > 3600000) delete rooms[id];
  }
}, 20000);
