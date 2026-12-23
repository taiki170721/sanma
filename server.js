// 索子麻雀サーバー（Node.js 18以上、追加パッケージ不要）
const http = require('http'), fs = require('fs'), path = require('path');
const PORT = process.env.PORT || 3000, CPU = 'cpu', cmp = (a, b) => a - b;
const rooms = {};

// ---------- 歴代ランキング（半荘戦の最終持ち点。三麻・四麻で別。ファイルに保存） ----------
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data'), RANK_FILE = path.join(DATA_DIR, 'ranking.json');
let ranking = { 3: [], 4: [] };
try {
  const j = JSON.parse(fs.readFileSync(RANK_FILE, 'utf8'));
  for (const k of [3, 4]) if (Array.isArray(j[k])) ranking[k] = j[k].filter(e => e && typeof e.name === 'string' && Number.isFinite(e.pts) && Number.isFinite(e.t)).slice(0, 20);
} catch (e) { /* 初回はファイルなし */ }
function saveRank() {
  try { fs.mkdirSync(DATA_DIR, { recursive: true }); const tmp = RANK_FILE + '.tmp'; fs.writeFileSync(tmp, JSON.stringify(ranking)); fs.renameSync(tmp, RANK_FILE); }
  catch (e) { console.error('ランキングの保存に失敗: ' + e.message); }
}
const rankView = () => ({ 3: ranking[3].slice(0, 5), 4: ranking[4].slice(0, 5) });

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
// 副露を除いた k 面子＋雀頭の全分解（s=順子, t=刻子）
function decomp(c, k) {
  const res = [], seen = new Set(), st = [];
  const rec = (pair, i) => {
    while (i <= 9 && !c[i]) i++;
    if (i > 9) {
      const key = pair + ':' + st.map(x => x.k + x.t).sort().join(',');
      if (!seen.has(key)) { seen.add(key); res.push({ pair, sets: st.slice() }); }
      return;
    }
    if (c[i] >= 3) { c[i] -= 3; st.push({ k: 't', t: i }); rec(pair, i); st.pop(); c[i] += 3; }
    if (i <= 7 && c[i + 1] > 0 && c[i + 2] > 0) { c[i]--; c[i + 1]--; c[i + 2]--; st.push({ k: 's', t: i }); rec(pair, i); st.pop(); c[i]++; c[i + 1]++; c[i + 2]++; }
  };
  for (let p = 1; p <= 9; p++) if (c[p] >= 2) { c[p] -= 2; rec(p, 1); c[p] += 2; }
  return res.filter(d => d.sets.length === k);
}
const cnt = (arr, t) => arr.filter(x => x === t).length;
const arr = (n, f) => Array.from({ length: n }, f);

// ---------- 部屋 ----------
const fmj = n => { const neg = n < 0; n = Math.abs(Math.round(n)); let s = ''; for (const [v, c] of [[1e12, '兆'], [1e8, '億'], [1e4, '万']]) { const q = Math.floor(n / v); if (q) { s += q + c; n -= q * v; } } if (n || !s) s += n; return (neg ? '−' : '') + s; };
function Room(id) {
  const R = { id, cl: new Map(), toks: [], names: {}, opt: { n: 3, g: 'h', m: 'n' }, t: Date.now() };
  let S = null, W = [], D = [], claims = {}, chq = [], cT = false;
  const later = (f, ms) => { const g = S; setTimeout(() => { if (S === g) f(); }, ms); }; // 対局が中止・作り直されたら古いタイマーは捨てる
  const nm = s => R.names[S.seats[s]] || (S.seats[s] === CPU ? 'CPU' + (s + 1) : '席' + (s + 1));
  const mz = s => S.melds[s].every(m => m.k === 'ankan');
  const canR = s => !S.riichi[s] && mz(s); // とびなし：持ち点が足りなくても、マイナスでもリーチできる
  const kanOk = () => S.kans < 4 && W.length > 0;
  const waits = h => { const r = []; for (let t = 1; t <= 9; t++) if (win(h.concat(t))) r.push(t); return r; };
  const canRon = (s, t) => {
    const h = S.hands[s]; if (!win(h.concat(t))) return false;
    return !S.missed[s] && !waits(h).some(x => S.dh[s].includes(x));
  };
  const claimOk = () => W.length > 0 && !S.last.kk;
  const canPon = (s, t) => claimOk() && !S.riichi[s] && cnt(S.hands[s], t) >= 2;
  const canKan = (s, t) => claimOk() && !S.riichi[s] && cnt(S.hands[s], t) >= 3 && kanOk();
  const rm4 = (h, t) => { const r = h.slice(); for (let i = 0; i < 4; i++) r.splice(r.indexOf(t), 1); return r; };
  const kanList = s => {
    if (!kanOk()) return []; const h = S.hands[s];
    return [...new Set(h)].filter(t => {
      const c = cnt(h, t);
      if (c >= 4) return !S.riichi[s] || (h[h.length - 1] === t && waits(h.slice(0, -1)).join() === waits(rm4(h, t)).join());
      return !S.riichi[s] && c >= 1 && S.melds[s].some(m => m.k === 'pon' && m.t === t);
    });
  };

  function view(tok) {
    if (!S) return { lobby: 1, n: R.toks.length, host: R.toks[0] === tok, joined: R.toks.includes(tok), names: R.toks.map((t, i) => R.names[t] || '席' + (i + 1)), opt: R.opt, rank: rankView() };
    const me = S.seats.indexOf(tok), end = S.phase === 'end' || S.phase === 'over';
    const v = { opt: S.phase === 'over' ? R.opt : S.opt, n: S.n, total: S.total, honba: S.honba, names: S.seats.map((_, i) => nm(i)), me, seats: S.seats.map(s => s === CPU ? 1 : 0), pts: S.pts, k: S.k, dealer: S.dealer, melds: S.melds, disc: S.disc, riichi: S.riichi, rIdx: S.rIdx, pot: S.pot, ind: S.ind, turn: S.turn, phase: S.phase, last: S.last, wait: S.wait, msg: S.msg, res: S.res, wallN: S.wallN, host: R.toks[0] === tok };
    v.hands = S.hands.map((h, i) => (i === me || end) ? h : h.length);
    if (S.phase === 'end' && S.win) v.win = S.win;
    if (S.phase === 'end') { v.prev = S.base; v.dl = S.pts.map((p, i) => p - S.base[i]); }
    if (S.phase === 'over') { v.rank = rankView(); v.recId = S.recId; }
    if (S.showUra) v.ura = D.slice(5, 6 + S.kans);
    if (me >= 0 && S.phase === 'discard' && S.turn === me) {
      const h = S.hands[me];
      if (canR(me)) v.rt = [...new Set(h)].filter(t => tenpai(without(h, t)));
      v.kn = kanList(me);
    }
    if (me >= 0 && S.phase === 'claim' && S.wait.includes(me)) v.cl = { pon: canPon(me, S.last.t), kan: canKan(me, S.last.t) };
    if (me >= 0 && S.phase !== 'over') { const hh = S.hands[me]; if (hh.length % 3 === 1) { const w = waits(hh); v.fur = w.length > 0 && (S.missed[me] || w.some(x => S.dh[me].includes(x))); } }
    return v;
  }
  R.pub = () => { R.t = Date.now(); R.cl.forEach((c, tok) => c.res.write('data: ' + JSON.stringify(view(tok)) + '\n\n')); };
  R.join = tok => { if (!S && !R.toks.includes(tok) && R.toks.length < 4) R.toks.push(tok); };
  R.leave = tok => { if (!S) R.toks = R.toks.filter(x => x !== tok); };

  function startGame() {
    const o = R.opt, n = o.n, seats = R.toks.slice(0, n); while (seats.length < n) seats.push(CPU);
    for (let i = seats.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [seats[i], seats[j]] = [seats[j], seats[i]]; } // 席順（起家）は毎回ランダム
    S = { n, opt: { ...o }, total: n * (o.g === 'h' ? 2 : 1), seats, pts: Array(n).fill(n === 3 ? 35000 : 25000), k: 0, pot: 0, honba: 0 };
    startKyoku();
  }
  function startKyoku() {
    const n = S.n; W = []; for (let t = 1; t <= 9; t++) for (let i = 0; i < 12; i++) W.push(t);
    for (let i = W.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [W[i], W[j]] = [W[j], W[i]]; }
    D = W.splice(0, 14); S.ind = [D[0]]; S.kans = 0; S.showUra = false; // 王牌: 0-4ドラ表示 5-9裏 10-13嶺上
    S.base = S.pts.slice(); S.dealer = S.k % n; S.hands = arr(n, () => W.splice(0, 13).sort(cmp));
    S.melds = arr(n, () => []); S.disc = arr(n, () => []); S.dh = arr(n, () => []);
    S.riichi = Array(n).fill(false); S.dbl = Array(n).fill(false); S.rIdx = Array(n).fill(-1); S.ippatsu = Array(n).fill(false); S.missed = Array(n).fill(false); S.called = false; S.rinshan = false; S.drawn = false;
    S.res = ''; S.win = null; S.wait = []; S.last = null; S.turn = S.dealer;
    S.msg = `${S.k < n ? '東' : '南'}${S.k % n + 1}局${S.honba ? '　' + S.honba + '本場' : ''}　親は${nm(S.dealer)}`;
    drawFor();
  }
  function drawFor() {
    if (!W.length) { S.phase = 'end'; S.res = '流局（牌が尽きました）'; S.msg = ''; S.wallN = 0; R.pub(); later(() => next(true), 5000); return; }
    S.hands[S.turn].push(W.pop()); S.wallN = W.length; S.rinshan = false; S.drawn = true; S.phase = 'discard'; R.pub();
    if (S.seats[S.turn] === CPU) later(cpuTurn, 900);
  }
  function cpuTurn() {
    if (S.phase !== 'discard' || S.seats[S.turn] !== CPU) return;
    const s = S.turn, h = S.hands[s];
    if (S.drawn && win(h)) return doWin(s, 'tsumo');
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
    S.ippatsu[seat] = false; if (!S.riichi[seat]) S.missed[seat] = false;
    h.splice(i, 1); h.sort(cmp); S.disc[seat].push(t); S.dh[seat].push(t); S.last = { t, from: seat }; S.phase = 'claim'; claims = {}; S.wait = [];
    if (rii) { S.riichi[seat] = true; S.dbl[seat] = !S.called && S.disc[seat].length === 1; S.rIdx[seat] = S.disc[seat].length - 1; S.ippatsu[seat] = true; S.pts[seat] -= 1000; S.pot += 1000; }
    for (let s = 0; s < S.n; s++) {
      if (s === seat) continue;
      const ron = canRon(s, t);
      if (S.seats[s] === CPU) claims[s] = ron ? 'ron' : 'pass';
      else if (R.cl.has(S.seats[s])) S.wait.push(s); else claims[s] = 'pass'; // 何もできない人も必ず止める（止まるかどうかで和了が分からないように）
    }
    S.msg = `${nm(seat)}が${rii ? 'リーチ！' : ''}${t}索を切りました`;
    if (!S.wait.length) { R.pub(); later(resolve, 400); return; }
    R.pub();
  }
  const flushChombo = () => { cT = false; if (!S || S.phase === 'end' || S.phase === 'over' || !chq.length) { chq = []; return; } if (S.phase === 'claim') return; const c = chq[0]; chq = []; chombo(c.seat, c.why); };
  function chomboQ(seat, why) { // 和了とチョンボが同時に起きたら、和了を優先する
    if (S.phase === 'end' || S.phase === 'over') return;
    chq.push({ seat, why });
    if (S.phase === 'claim') { claims[seat] = 'pass'; S.wait = S.wait.filter(s => s !== seat); if (!S.wait.length) resolve(); else R.pub(); return; }
    if (!cT) { cT = true; later(flushChombo, 600); }
  }
  function claimAct(seat, a) {
    if (S.phase !== 'claim' || !S.wait.includes(seat)) return;
    const t = S.last.t;
    if ((a === 'pon' || a === 'kan') && (S.last.kk || (a === 'pon' ? !canPon(seat, t) : !canKan(seat, t)))) { chomboQ(seat, `できない${a === 'pon' ? 'ポン' : 'カン'}を押した`); return; }
    if (S.last.kk && a !== 'pass' && a !== 'ron') return;
    if (a === 'ron' && !canRon(seat, t)) return;
    if (a === 'pon' && !canPon(seat, t)) return;
    if (a === 'kan' && !canKan(seat, t)) return;
    if (a === 'pass' && canRon(seat, t)) S.missed[seat] = true; // 見逃し
    claims[seat] = a; S.wait = S.wait.filter(s => s !== seat);
    if (!S.wait.length) resolve(); else R.pub();
  }
  function kanDraw(seat) { // 嶺上牌を引き、新ドラ表示牌をめくる
    S.called = true; S.ippatsu = S.ippatsu.map(() => false); S.wait = [];
    const h = S.hands[seat]; h.sort(cmp); h.push(D[10 + S.kans]); S.rinshan = true; S.drawn = true; S.kans++; S.ind.push(D[S.kans]);
    S.turn = seat; S.phase = 'discard'; R.pub();
  }
  function resolve() {
    if (S.phase !== 'claim') return; const { t, from } = S.last;
    const rs = []; for (let k = 1; k < S.n; k++) { const s = (from + k) % S.n; if (claims[s] === 'ron') rs.push(s); } // ダブロン・トリプルロン
    if (rs.length) { S.wait = []; chq = []; doRons(rs); return; }
    if (chq.length) { const c = chq[0]; chq = []; S.wait = []; chombo(c.seat, c.why); return; } // ロンがなければチョンボを先に処理
    if (S.last.kk) { S.wait = []; kanDraw(from); return; } // 槍槓されなかった加槓
    for (let k = 1; k < S.n; k++) {
      const s = (from + k) % S.n, a = claims[s];
      if (a === 'pon' || a === 'kan') {
        const h = S.hands[s]; for (let n = 0; n < (a === 'pon' ? 2 : 3); n++) h.splice(h.indexOf(t), 1);
        S.melds[s].push({ t, k: a === 'pon' ? 'pon' : 'minkan' }); S.disc[from].pop(); S.wait = [];
        if (a === 'kan') { S.msg = `${nm(s)}がカン`; kanDraw(s); return; }
        S.turn = s; S.phase = 'discard'; S.drawn = false; S.called = true; S.ippatsu = S.ippatsu.map(() => false); S.msg = `${nm(s)}がポン`; R.pub(); return;
      }
    }
    S.turn = (from + 1) % S.n; S.wait = []; drawFor();
  }
  function kan(seat, t) { // 暗槓・加槓
    if (S.phase !== 'discard' || S.turn !== seat || !kanList(seat).includes(t)) return;
    const h = S.hands[seat];
    S.msg = `${nm(seat)}がカン（${t}索）`;
    if (cnt(h, t) >= 4) { for (let i = 0; i < 4; i++) h.splice(h.indexOf(t), 1); S.melds[seat].push({ t, k: 'ankan' }); kanDraw(seat); }
    else { h.splice(h.indexOf(t), 1); S.melds[seat].find(m => m.k === 'pon' && m.t === t).k = 'kakan'; chankan(seat, t); }
  }
  function chankan(seat, t) { // 加槓に対するロン（槍槓）の確認
    S.phase = 'claim'; claims = {}; S.wait = []; S.last = { t, from: seat, kk: 1 };
    for (let s = 0; s < S.n; s++) {
      if (s === seat) continue;
      const ron = canRon(s, t);
      if (S.seats[s] === CPU) claims[s] = ron ? 'ron' : 'pass';
      else if (R.cl.has(S.seats[s])) S.wait.push(s); else claims[s] = 'pass';
    }
    if (!S.wait.length) { resolve(); return; }
    R.pub();
  }
  function winPress(seat) {
    const h = S.hands[seat];
    if (S.phase === 'discard' && S.turn === seat && S.drawn && win(h)) doWin(seat, 'tsumo');
    else if (S.phase === 'claim' && S.last.from !== seat && win(h.concat(S.last.t))) {
      if (canRon(seat, S.last.t)) claimAct(seat, 'ron'); else chomboQ(seat, 'フリテンなのに和了');
    } else if (S.phase === 'discard' || S.phase === 'claim') chomboQ(seat);
  }
  function yakuOf(seat, kind, hand, ms, wt, menzen, c, all, fo) { // 通常役（ドラ除く）。解釈が複数あるときは翻数最大のもの
    let bestHan = -1, bestL = null, bestFu = 30; const aoten = S.opt.m === 'a';
    const consider = (L, fu) => { const h = L.reduce((a, y) => a + y[1], 0), key = fo ? fu : aoten ? fu * Math.pow(2, h) : h; if (key > bestHan) { bestHan = key; bestL = L; bestFu = fu; } };
    const tan = all.every(t => t >= 2 && t <= 8) ? [['断幺九', 1]] : [];
    const chin = [[menzen ? '清一色' : '清一色（副露）', menzen ? 6 : 5]];
    if (menzen && hand.length === 14 && c.every(x => x === 0 || x === 2)) consider([['七対子', 2], ...chin, ...tan], 25);
    const kans = ms.filter(m => m.k !== 'pon').length;
    for (const Dc of decomp(c, 4 - ms.length)) {
      const pls = [];
      if (Dc.pair === wt) pls.push({ w: 'tanki' });
      Dc.sets.forEach((x, i) => {
        if (x.k === 't' && x.t === wt) pls.push({ w: 'shanpon', i });
        if (x.k === 's' && wt >= x.t && wt <= x.t + 2) pls.push({ w: wt === x.t + 1 ? 'kanchan' : wt === x.t ? (x.t === 7 ? 'penchan' : 'ryanmen') : (x.t === 1 ? 'penchan' : 'ryanmen'), i });
      });
      for (const p of pls) {
        const sets = Dc.sets.map((x, i) => ({ ...x, conc: !(kind === 'ron' && p.w === 'shanpon' && p.i === i) })).concat(ms.map(m => ({ k: 't', t: m.t, conc: m.k === 'ankan', kan: m.k !== 'pon' })));
        const seqs = sets.filter(x => x.k === 's'), L = [...chin, ...tan];
        if (menzen && ms.length === 0 && seqs.length === 4 && p.w === 'ryanmen') L.push(['平和', 1]);
        if (menzen) {
          const m = {}; seqs.forEach(x => m[x.t] = (m[x.t] || 0) + 1);
          const pk = Object.values(m).reduce((a, v) => a + (v >> 1), 0);
          if (pk >= 2) L.push(['二盃口', 3]); else if (pk === 1) L.push(['一盃口', 1]);
        }
        if ([1, 4, 7].every(t => seqs.some(x => x.t === t))) L.push(['一気通貫', menzen ? 2 : 1]);
        if (sets.every(x => x.k === 't')) L.push(['対々和', 2]);
        if (sets.filter(x => x.k === 't' && x.conc).length === 3) L.push(['三暗刻', 2]);
        if (kans === 3) L.push(['三槓子', 2]);
        if (seqs.length && (Dc.pair === 1 || Dc.pair === 9) && sets.every(x => x.k === 't' ? (x.t === 1 || x.t === 9) : (x.t === 1 || x.t === 7))) L.push(['純全帯幺九', menzen ? 3 : 2]);
        let fu = 20;
        if (L.some(y => y[0] === '平和')) fu = kind === 'tsumo' ? 20 : 30;
        else {
          if (menzen && kind === 'ron') fu += 10; else if (kind === 'tsumo') fu += 2;
          sets.forEach(x => { if (x.k === 't') fu += ((x.t === 1 || x.t === 9) ? 2 : 1) * (x.conc ? 4 : 2) * (x.kan ? 4 : 1); });
          if (p.w === 'kanchan' || p.w === 'penchan' || p.w === 'tanki') fu += 2;
          if (!menzen && fu === 20) fu = 30;
          fu = Math.ceil(fu / 10) * 10;
        }
        consider(L, fu);
      }
    }
    const L = bestL || [...chin, ...tan]; L.fu = bestFu;
    if (S.riichi[seat]) L.push(S.dbl[seat] ? ['ダブルリーチ', 2] : ['リーチ', 1]);
    if (S.riichi[seat] && S.ippatsu[seat]) L.push(['一発', 1]);
    if (kind === 'tsumo' && menzen) L.push(['門前ツモ', 1]);
    if (kind === 'tsumo' && S.rinshan) L.push(['嶺上開花', 1]);
    if (kind === 'tsumo' && !S.rinshan && !W.length) L.push(['海底摸月', 1]);
    if (kind === 'ron' && S.last.kk) L.push(['槍槓', 1]);
    if (kind === 'ron' && !S.last.kk && !W.length) L.push(['河底撈魚', 1]);
    return L;
  }
  function doWin(seat, kind) { finishWins([seat], kind); }
  function doRons(list) { finishWins(list, 'ron'); }
  function finishWins(list, kind) { // list は放銃者の次の席から近い順。本場と供託は先頭の人だけが受け取る
    chq = []; const before = S.pts.slice(), txt = list.map((s, i) => settle(s, kind, i === 0)), ren = list.includes(S.dealer);
    S.win = { to: list[0], tos: list, from: kind === 'ron' ? S.last.from : -1, kind, dl: S.pts.map((p, i) => p - before[i]) };
    S.showUra = list.some(s => S.riichi[s]); S.phase = 'end'; S.wait = [];
    S.res = (list.length > 1 ? (list.length === 2 ? 'ダブロン！' : 'トリプルロン！') + '<br>' : '') + txt.join('<br>') + (ren ? '　親の連荘' : '');
    if (ren) S.honba++; else S.honba = 0;
    R.pub(); later(() => next(!ren), 8000);
  }
  function settle(seat, kind, first) {
    if (kind === 'ron') S.hands[seat].push(S.last.t);
    const ms = S.melds[seat], hand = S.hands[seat], menzen = ms.every(m => m.k === 'ankan');
    const all = hand.concat(...ms.map(m => Array(m.k === 'pon' ? 3 : 4).fill(m.t)));
    const c = Array(10).fill(0); hand.forEach(t => c[t]++);
    const wt = hand[hand.length - 1], ym = [];
    if (all.every(t => [2, 3, 4, 6, 8].includes(t))) ym.push(['緑一色', 1]);
    if (all.every(t => t === 1 || t === 9)) ym.push(['清老頭', 1]);
    if (!ms.length && c[1] >= 3 && c[9] >= 3 && [2, 3, 4, 5, 6, 7, 8].every(i => c[i] >= 1)) {
      const b = c.slice(); b[wt]--; const pure = b[1] === 3 && b[9] === 3 && [2, 3, 4, 5, 6, 7, 8].every(i => b[i] === 1);
      ym.push(pure ? ['純正九蓮宝燈', 2] : ['九蓮宝燈', 1]);
    }
    if (menzen) {
      let n3 = 0, n2 = 0, bad = false;
      for (let i = 1; i <= 9; i++) { if (c[i] === 3) n3++; else if (c[i] === 2) n2++; else if (c[i]) bad = true; }
      if (!bad && n3 + ms.length === 4 && n2 === 1) { if (c[wt] === 2) ym.push(['四暗刻単騎', 2]); else if (kind === 'tsumo') ym.push(['四暗刻', 1]); }
    }
    if (ms.filter(m => m.k !== 'pon').length === 4) ym.push(['四槓子', 1]);
    if (kind === 'tsumo' && !S.called) {
      if (seat === S.dealer && S.disc.every(d => !d.length)) ym.push(['天和', 1]);
      else if (seat !== S.dealer && !S.disc[seat].length) ym.push(['地和', 1]);
    }
    if (kind === 'ron' && !S.called && seat !== S.dealer && !S.disc[seat].length) ym.push(['人和', 1]);
    const parts = [], aoten = S.opt.m === 'a', c100 = x => Math.ceil(x / 100) * 100; let han = 0, base, fu = 30, basic = 0;
    if (ym.length) {
      const m = ym.reduce((x, y) => x + y[1], 0); base = 32000 * m; han = 13 * m;
      ym.forEach(y => parts.push(y[0] + `（${y[1] > 1 ? 'ダブル役満' : '役満'}${aoten ? ` ${13 * y[1]}翻` : ''}）`));
    }
    if (!ym.length || aoten) { // 通常計算では役満が優先。青天井では役満に通常役・ドラ・リーチなども複合して翻を足す
      const dc = ids => ids.reduce((a, i) => a + cnt(all, i % 9 + 1), 0);
      const dora = dc(S.ind), ura = S.riichi[seat] ? dc(D.slice(5, 6 + S.kans)) : 0;
      const yl = yakuOf(seat, kind, hand, ms, wt, menzen, c, all); fu = yl.fu; yl.forEach(y => { han += y[1]; parts.push(`${y[0]} ${y[1]}翻`); });
      if (dora) { han += dora; parts.push(`ドラ ${dora}翻`); }
      if (ura) { han += ura; parts.push(`裏ドラ ${ura}翻`); }
      base = han >= 13 ? 32000 : han >= 11 ? 24000 : han >= 8 ? 16000 : han >= 6 ? 12000 : 8000;
    }
    if (aoten) { basic = fu * Math.pow(2, han + 2); base = c100(basic * (seat === S.dealer ? 6 : 4)); } // 青天井：符×2^(翻+2)、上限なし
    if (seat === S.dealer && !aoten) base *= 1.5;
    // 本場：ロンは300点、ツモは払う人が100点ずつ（3人なら合計200点＝自摸損）
    const pb = 100 * S.honba, bonus = kind === 'ron' ? (first ? 300 * S.honba : 0) : pb * (S.n - 1), ren = seat === S.dealer; let got = 0, ts = '', tot = 0;
    if (kind === 'ron') { got = base + bonus; S.pts[S.last.from] -= got; }
    else { // ツモ：親が和了なら全員が同額、子が和了なら親が子の倍を払う（3人のときは払う人が2人だけ＝自摸損）
      const cq = aoten ? c100(basic) : Math.ceil(base / 4 / 100) * 100, dq = aoten ? c100(basic * 2) : Math.ceil(base / 2 / 100) * 100, aq = aoten ? c100(basic * 2) : Math.ceil(base / 3 / 100) * 100;
      for (let o = 0; o < S.n; o++) if (o !== seat) { const q = ren ? aq : o === S.dealer ? dq : cq, g = q + pb; S.pts[o] -= g; got += g; tot += q; }
      ts = ren ? `（${fmj(aq)}オール）` : `（子${fmj(cq)}・親${fmj(dq)}）`;
    }
    const potGot = first ? S.pot : 0; S.pts[seat] += got + potGot; if (first) S.pot = 0;
    return `${nm(seat)}の${kind === 'ron' ? 'ロン' : 'ツモ'}和了　${parts.join('、')}　${aoten ? `${fu}符${han}翻　` : ym.length ? '' : `合計${han}翻　`}${fmj(kind === 'ron' ? base : tot)}点${ts}${bonus ? `＋${S.honba}本場${fmj(bonus)}点` : ''}${potGot ? `（供託${fmj(potGot)}点を獲得）` : ''}`;
  }
  function chombo(seat, why) {
    chq = []; const d = seat === S.dealer, ao = S.opt.m === 'a', B = d ? 48000 : 32000, bs = 30 * Math.pow(2, 28), // 通常計算は役満罰符。青天井だけダブル役満罰符（26翻30符と同じ額）で、親のチョンボは親流れ
      aq = ao ? Math.ceil(bs * 2 / 100) * 100 : Math.ceil(B / 3 / 100) * 100, dq = ao ? Math.ceil(bs * 2 / 100) * 100 : Math.ceil(B / 2 / 100) * 100, cq = ao ? Math.ceil(bs / 100) * 100 : Math.ceil(B / 4 / 100) * 100; let T = 0;
    for (let o = 0; o < S.n; o++) if (o !== seat) { const g = d ? aq : o === S.dealer ? dq : cq; S.pts[o] += g; S.pts[seat] -= g; T += g; }
    S.phase = 'end'; S.wait = [];
    S.res = `${nm(seat)}がチョンボ！${why ? `（${why}）` : ''}${ao ? 'ダブル' : ''}役満罰符（${fmj(T)}点）　${d && ao ? '親が流れ、次の局へ進みます' : 'この局をやり直します'}`;
    if (d && ao) S.honba = 0;
    R.pub(); later(() => next(d && ao), 7000);
  }
  function recordRank() { // 半荘戦が最後まで終わったときだけ、人間の最終持ち点を記録（名前はこの時点のもの）
    if (S.opt.g !== 'h' || S.opt.m === 'a' || S.seats.every(t => t === CPU)) return;
    const g = Date.now(); S.recId = g; const list = ranking[S.n];
    S.seats.forEach((t, i) => { if (t !== CPU) list.push({ name: nm(i), pts: S.pts[i], t: g }); });
    list.sort((a, b) => b.pts - a.pts || a.t - b.t); ranking[S.n] = list.slice(0, 20); saveRank();
  }
  function next(adv) { if (adv) S.k++; if (S.k >= S.total) { S.phase = 'over'; S.res = ''; recordRank(); R.pub(); return; } startKyoku(); }

  R.handle = (tok, a) => {
    if (!a || typeof a !== 'object') return;
    if (a.a === 'name') {
      const n = String(a.n || '').replace(/[\u0000-\u001f<>&"'`]/g, '').trim().slice(0, 12);
      if (!n) delete R.names[tok]; else if (R.names[tok] !== undefined || Object.keys(R.names).length < 30) R.names[tok] = n;
      R.pub(); return;
    }
    if (a.a === 'opt') {
      if (R.toks[0] === tok && (!S || S.phase === 'over')) {
        const o = R.opt;
        if (a.k === 'n' && (a.v === 3 || a.v === 4)) o.n = a.v; else if (a.k === 'g' && (a.v === 'e' || a.v === 'h')) o.g = a.v; else if (a.k === 'm' && (a.v === 'n' || a.v === 'a')) o.m = a.v;
        R.pub();
      }
      return;
    }
    if (a.a === 'start') { if (R.toks[0] === tok && (!S || S.phase === 'over')) startGame(); return; }
    if (!S) return; const s = S.seats.indexOf(tok); if (s < 0) return;
    if (a.a === 'quit') { // 対局を中止してロビーに戻る（席に着いている人なら誰でも）。観戦中の人は次の参加者として席に入る
      S = null; W = []; D = []; claims = {};
      R.toks = R.toks.filter(x => R.cl.has(x));
      R.cl.forEach((_, t) => { if (!R.toks.includes(t) && R.toks.length < 4) R.toks.push(t); });
      R.pub(); return;
    }
    if (a.a === 'd') discard(s, +a.t, !!a.r);
    else if (a.a === 'pon' || a.a === 'pass') claimAct(s, a.a);
    else if (a.a === 'kan') { if (S.phase === 'claim') claimAct(s, 'kan'); else kan(s, +a.t); }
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
