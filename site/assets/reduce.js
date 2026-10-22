// Reducibility: ring traces, chromograms, and the Kempe co-closure.
//
// Mirrors 4ct/FourColor/Chromogram.lean (`GramSymbol`, `matchStep`, `matchg`, `balanced`,
// `KempeClosed`, `KempeCoclosure`) and the shape of the check in
// 4ct/FourColor/CfReducible.lean.
//
// A *configuration* here is a near-triangulation: a ring of n vertices in a cycle with a
// few interior vertices inside it. This is the dual of the Lean's picture — the Lean
// colours the *faces* of a hypermap (`Hypermap.Coloring`) and a configuration's ring is a
// list of darts — but it is the usual way configurations are drawn, and the trace algebra
// is the same.
//
// What this computes, and how it differs from the Lean:
//   * It computes classical **D-reducibility**: every ring trace lies in the Kempe
//     co-closure of the traces that extend to the interior.
//   * The Lean checks **C-reducibility** (`CfReducible`, `Hypermap.CReducible`): the ring
//     traces of a *contracted* map must lie in the co-closure of the ring traces, because
//     the source data for D-reducible configurations was completed with a contraction.
//   * The Lean does not compute the greatest fixpoint the way the loop below does: it
//     checks a certificate (`checkReducible` compares two `Ctree`s; the bulk engine packs
//     a trace set into one natural number with 3^(n-1) bits) and *proves* that passing the
//     check implies co-closure (`check_reducible_valid`).

import { COLORS, NONZERO, C0, C1, C2, C3, sum, trace, EDGE_PERMS, mapPerm } from "./traces.js";

// ---------------------------------------------------------------- chromograms
export const PUSH = "push", SKIP = "skip", POP0 = "pop0", POP1 = "pop1";
export const GRAM_SYMBOLS = [PUSH, SKIP, POP0, POP1];
export const GRAM_GLYPH = { push: "(", skip: "·", pop0: ")", pop1: "]" };

/** `matchStep e s bs`: consume colour `e` against symbol `s` with open chords `bs`
 *  (a list of parities, top first). `null` when they are incompatible. */
export function matchStep(e, s, bs) {
  if (e === C1) return s === SKIP ? bs : null;
  if (e === C2) {
    if (s === PUSH) return [false, ...bs];
    if (s === POP0) return bs.length && bs[0] === false ? bs.slice(1) : null;
    if (s === POP1) return bs.length && bs[0] === true ? bs.slice(1) : null;
    return null;
  }
  if (e === C3) {
    if (s === PUSH) return [true, ...bs];
    if (s === POP0) return bs.length && bs[0] === true ? bs.slice(1) : null;
    if (s === POP1) return bs.length && bs[0] === false ? bs.slice(1) : null;
    return null;
  }
  return null;   // c0 matches nothing
}

/** `matchg lb et w`: the trace matches the chromogram, ending with no open chord. */
export function matchg(lb, et, w) {
  if (et.length !== w.length) return false;
  let bs = lb;
  for (let i = 0; i < et.length; i++) {
    bs = matchStep(et[i], w[i], bs);
    if (bs === null) return false;
  }
  return bs.length === 0;
}

/** `matchpg lb et w`: the partial form, which leaves the open chords unconstrained. */
export function matchpg(lb, et, w) {
  if (et.length !== w.length) return false;
  let bs = lb;
  for (let i = 0; i < et.length; i++) { bs = matchStep(et[i], w[i], bs); if (bs === null) return false; }
  return true;
}

/** `balanced d b w`. */
export function balanced(d, b, w) {
  for (const s of w) {
    if (s === PUSH) d += 1;
    else if (s === SKIP) b = !b;
    else if (s === POP0) { if (d === 0) return false; d -= 1; }
    else if (s === POP1) { if (d === 0) return false; d -= 1; b = !b; }
  }
  return d === 0 && !b;
}

/** Every chromogram the trace matches. At each colour there are at most two legal
 *  symbols, so this enumeration is cheap. */
export function chromogramsOf(et) {
  const out = [];
  const go = (i, bs, w) => {
    if (i === et.length) { if (bs.length === 0) out.push([...w]); return; }
    for (const s of GRAM_SYMBOLS) {
      const bs2 = matchStep(et[i], s, bs);
      if (bs2 === null) continue;
      w.push(s); go(i + 1, bs2, w); w.pop();
    }
  };
  go(0, [], []);
  return out;
}

// ---------------------------------------------------------------- the trace universe
const keyOf = (l) => l.join("");
/** All zero-free colour lists of length n. A Kempe-closed set can contain nothing else:
 *  `matchStep` rejects c0, so a trace containing c0 has no chromogram at all. */
export function universe(n) {
  const out = [];
  const go = (i, cur) => { if (i === n) { out.push([...cur]); return; } for (const c of NONZERO) { cur.push(c); go(i + 1, cur); cur.pop(); } };
  go(0, []);
  return out;
}

/** The greatest `KempeClosed` set of length-n traces disjoint from `P`.
 *  A trace is in the co-closure of `P` exactly when it is *not* in this set — the role
 *  `kempeTree` plays in CfReducible.lean (`not_mem_kempeTree_iff`). */
export function kempeTree(n, P) {
  const U = universe(n);
  const idx = new Map(U.map((et, i) => [keyOf(et), i]));
  const inP = new Uint8Array(U.length);
  for (const et of P) { const i = idx.get(keyOf(et)); if (i !== undefined) inP[i] = 1; }
  // chromograms of each trace, and the traces matching each chromogram
  const grams = U.map((et) => chromogramsOf(et).map(keyOf));
  const matching = new Map();
  U.forEach((et, i) => { for (const g of grams[i]) matching.set(g, [...(matching.get(g) || []), i]); });
  const permImages = U.map((et) => Object.values(EDGE_PERMS).map((g) => idx.get(keyOf(mapPerm(g, et)))));
  const inS = U.map((_, i) => !inP[i]);
  let changed = true, rounds = 0;
  while (changed) {
    changed = false; rounds++;
    for (let i = 0; i < U.length; i++) {
      if (!inS[i]) continue;
      // closed under colour permutations
      if (permImages[i].some((j) => !inS[j])) { inS[i] = false; changed = true; continue; }
      // some chromogram all of whose matching traces are still in S
      const ok = grams[i].some((g) => matching.get(g).every((j) => inS[j]));
      if (!ok) { inS[i] = false; changed = true; }
    }
  }
  return { universe: U, inTree: inS, rounds, grams, matching, index: idx };
}

/** `KempeCoclosure P et`, computed as "not in the tree". */
export function kempeCoclosure(n, P) {
  const t = kempeTree(n, P);
  return { ...t, inCoclosure: t.inTree.map((b) => !b) };
}

// ---------------------------------------------------------------- configurations
/** A configuration: a ring of `ring` vertices in a cycle, `inner` interior vertices named
 *  by `names`, interior edges `innerEdges`, and `ringEdges[k]` the ring positions the k-th
 *  interior vertex is joined to. */
export function configuration(cfg) {
  const { ring, names, innerEdges, ringEdges } = cfg;
  return { ...cfg, inner: names.length,
    degree: names.map((_, k) => ringEdges[k].length + innerEdges.filter(([a, b]) => a === k || b === k).length) };
}

/** Does a ring colouring extend to the interior? Returns an interior colouring or null. */
export function extend(C, rc) {
  const k = C.inner, col = new Array(k).fill(-1);
  const go = (i) => {
    if (i === k) return true;
    for (const c of COLORS) {
      if (C.ringEdges[i].some((p) => rc[p] === c)) continue;
      if (C.innerEdges.some(([a, b]) => (a === i && col[b] === c) || (b === i && col[a] === c))) continue;
      col[i] = c;
      if (go(i + 1)) return true;
      col[i] = -1;
    }
    return false;
  };
  return go(0) ? [...col] : null;
}

/** Proper ring colourings of the ring cycle (consecutive entries differ, cyclically). */
export function ringColoringsOf(C) {
  const out = [], cur = [];
  const go = (i) => {
    if (i === C.ring) { if (cur[C.ring - 1] !== cur[0]) out.push([...cur]); return; }
    for (const c of COLORS) { if (i > 0 && c === cur[i - 1]) continue; cur.push(c); go(i + 1); cur.pop(); }
  };
  go(0);
  return out;
}

/** The ring traces of the configuration's colourings: `RingTrace` of Coloring.lean,
 *  grouped by trace, each with whether it extends to the interior. */
export function traceReport(C) {
  const byTrace = new Map();
  for (const rc of ringColoringsOf(C)) {
    const et = trace(rc), k = keyOf(et);
    const r = byTrace.get(k) || { trace: et, colorings: [], extendable: false, witness: null };
    r.colorings.push(rc);
    if (!r.extendable) { const w = extend(C, rc); if (w) { r.extendable = true; r.witness = { rc, inner: w }; } }
    byTrace.set(k, r);
  }
  return [...byTrace.values()];
}

/** The classical D-reducibility verdict: is every ring trace in the Kempe co-closure of
 *  the traces that extend? */
export function dReducible(C) {
  const rep = traceReport(C);
  const good = rep.filter((r) => r.extendable).map((r) => r.trace);
  const co = kempeCoclosure(C.ring, good);
  const stuck = rep.filter((r) => !r.extendable && !co.inCoclosure[co.index.get(keyOf(r.trace))]);
  return { report: rep, good, coclosure: co, stuck,
    nTraces: rep.length, nGood: good.length, reducible: stuck.length === 0,
    treeSize: co.inTree.filter(Boolean).length, rounds: co.rounds };
}

export const PRESETS = {
  // Four degree-5 vertices in a diamond inside a ring of six: Birkhoff's 1913 configuration,
  // the first reducible configuration found beyond the ring sizes Kempe had settled.
  "birkhoff-diamond": configuration({
    ring: 6, names: ["A", "B", "C", "D"],
    innerEdges: [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3]],
    ringEdges: [[0, 1, 2], [2, 3], [5, 0], [3, 4, 5]],
    note: "the Birkhoff diamond: four pentagons inside a ring of six. Every interior vertex has degree five." }),
  // One interior vertex inside a ring of four: the classical "a country with at most four
  // neighbours is reducible", which is as far as Kempe's argument does work.
  "triangle-ring": configuration({
    ring: 4, names: ["A"], innerEdges: [], ringEdges: [[0, 1, 2, 3]],
    note: "one country inside a ring of four. A ring colouring that uses all four colours leaves the inside nothing, but a single Kempe flip always repairs it — this is as far as Kempe's 1879 argument does work (rings of three or fewer are easier still)." }),
  // The lone pentagon: unavoidable, but not reducible. This is where Kempe's 1879 proof
  // broke down.
  "nonreducible-toy": configuration({
    ring: 5, names: ["A"], innerEdges: [], ringEdges: [[0, 1, 2, 3, 4]],
    note: "one country inside a ring of five. A 5-ring can use all four colours, and Kempe's chain argument cannot always repair it: not reducible." }),
};
export const preset = (name) => PRESETS[name] || PRESETS["birkhoff-diamond"];
