// The four colours and edge traces, and the base-3 trace index the certificates use.
//
// Mirrors 4ct/FourColor/Color.lean (`Color`, `EdgePerm`, `partialTrace`, `completeTrace`,
// `trace`, `untrace`, `normTail`, `evenTrace`, `evenNormTail`) and
// 4ct/FourColor/Bulk/{Digits,Flip,Index}.lean (`digit`, `colourOfDigit`, `digitOfColour`,
// `partialOf`, `traceOf`, `indexOf`).
//
// A `Color` is one of 0,1,2,3. Colour addition in Color.lean is bitwise xor of the two-bit
// representation, so `add` is `^` and every colour is its own inverse (`Color.add_self`).

export const C0 = 0, C1 = 1, C2 = 2, C3 = 3;
export const COLORS = [C0, C1, C2, C3];
export const NONZERO = [C1, C2, C3];
export const NAMES = ["c0", "c1", "c2", "c3"];

export const add = (a, b) => a ^ b;                       // Color.add
export const sum = (l) => l.reduce((a, b) => a ^ b, C0);  // List.sum over Color
export const hi = (c) => (c & 2) !== 0;                   // Color.hi
export const lo = (c) => (c & 1) !== 0;                   // Color.lo
export const ofBits = (b1, b0) => (b1 ? 2 : 0) | (b0 ? 1 : 0);
export const countHi = (l) => l.filter(hi).length;        // Color.countHi

// `EdgePerm`: the six permutations of the three nonzero colours, fixing c0.
// `eIJK` sends c1 ↦ cI, c2 ↦ cJ, c3 ↦ cK; stored as the table [c0↦, c1↦, c2↦, c3↦].
export const EDGE_PERMS = {
  e123: [0, 1, 2, 3], e132: [0, 1, 3, 2], e213: [0, 2, 1, 3],
  e231: [0, 2, 3, 1], e312: [0, 3, 1, 2], e321: [0, 3, 2, 1],
};
export const EDGE_PERM_NAMES = Object.keys(EDGE_PERMS);
export const applyPerm = (g, c) => g[c];
export const mapPerm = (g, l) => l.map((c) => g[c]);
/** `Color.rotTo`: the rotation taking a nonzero colour to c1 (identity junk on c0). */
export const rotTo = (c) => (c === C2 ? EDGE_PERMS.e312 : c === C3 ? EDGE_PERMS.e231 : EDGE_PERMS.e123);

/** `Seq.pairmap f x [y1..yn] = [f x y1, f y1 y2, …]`. */
export const pairmap = (f, x, l) => l.map((y, i) => f(i === 0 ? x : l[i - 1], y));

/** `partialTrace (c :: l) = pairmap (+) c l`; the sums of adjacent colours. */
export const partialTrace = (l) => (l.length === 0 ? [] : pairmap(add, l[0], l.slice(1)));
/** `completeTrace et = et ++ [et.sum]`: append the redundant closing colour. */
export const completeTrace = (et) => [...et, sum(et)];
/** `trace`: the cyclic trace of a colouring. */
export const trace = (l) => (l.length === 0 ? [] : completeTrace(partialTrace(l)));
/** `rotTrace l = pairmap (+) (l.getLastD 0) l`: the right-rotated trace. */
export const rotTrace = (l) => (l.length === 0 ? [] : pairmap(add, l[l.length - 1], l));
/** `untrace c0 et = List.scanl (+) c0 et.dropLast`: recover the colouring from its trace. */
export const untrace = (c0, et) => {
  if (et.length === 0) return [];
  const out = [c0];
  for (let i = 0; i < et.length - 1; i++) out.push(out[i] ^ et[i]);
  return out;
};
/** `ProperTrace et = et.headD 0 ≠ 0`. */
export const properTrace = (et) => (et.length ? et[0] : C0) !== C0;
/** `normTail`: rotate so the head becomes c1, then drop it; `[c0]` on an improper trace. */
export const normTail = (et) => {
  if (et.length === 0) return [C0];
  if (et[0] === C0) return [C0];
  return mapPerm(rotTo(et[0]), et.slice(1));
};
/** `evenTail`: c2 occurs before c3, if at all. The foldr decides on the first of the two. */
export const evenTail = (l) => {
  for (const c of l) { if (c === C2) return true; if (c === C3) return false; }
  return true;
};
export const evenTrace = (et) => evenTail(normTail(et));
export const evenPerm = (et) => (evenTrace(et) ? EDGE_PERMS.e123 : EDGE_PERMS.e132);
/** `evenNormTail`: the canonical form of a trace used by the reducibility check. */
export const evenNormTail = (et) => mapPerm(evenPerm(et), normTail(et));
export const evenPartialTail = (l) => evenNormTail(partialTrace(l));

// ------------------------------------------------------------------ ring traces
// A ring colouring of a ring of n faces is a list of n colours with consecutive entries
// different (cyclically). Its `trace` is the list of the n sums of adjacent colours, so a
// ring trace is exactly a list of n nonzero colours summing to 0 (Color.lean's trace laws).

/** Every ring colouring of a ring of size n, as a list of colour lists. */
export function ringColorings(n) {
  const out = [];
  const cur = [];
  const go = (i) => {
    if (i === n) { if (cur[n - 1] !== cur[0]) out.push([...cur]); return; }
    for (const c of COLORS) {
      if (i > 0 && c === cur[i - 1]) continue;
      cur.push(c); go(i + 1); cur.pop();
    }
  };
  go(0);
  return out;
}

/** Every list of n nonzero colours summing to 0 — exactly the traces of ring colourings. */
export function ringTraces(n) {
  const out = [];
  const cur = [];
  const go = (i) => {
    if (i === n) { if (sum(cur) === C0) out.push([...cur]); return; }
    for (const c of NONZERO) { cur.push(c); go(i + 1); cur.pop(); }
  };
  if (n > 0) go(0);
  return out;
}

/** |{nonzero lists of length n summing to 0}| = (3^n + 3·(−1)^n)/4. */
export const ringTraceCount = (n) => (3 ** n + 3 * (n % 2 === 0 ? 1 : -1)) / 4;

// ------------------------------------------------------------------ the index encoding
// Bulk/Digits.lean: a trace of length m+1 is stored as its first m digits in base 3, so a
// *set* of traces of a ring of size n = m+1 is one natural number with 3^m bits.

export const digitOfColour = (c) => (c === C2 ? 1 : c === C3 ? 2 : 0);   // Bulk/Flip.lean
export const colourOfDigit = (d) => (d === 0 ? C1 : d === 1 ? C2 : C3);  // Bulk/Digits.lean
export const digit = (p, i) => Math.floor(i / 3 ** p) % 3;               // Bulk/Digits.lean
const range = (m) => [...Array(m).keys()];
/** `partialOf m i`: the first m colours of trace i. */
export const partialOf = (m, i) => range(m).map((p) => colourOfDigit(digit(p, i)));
/** `traceOf m i`: trace i, its m digits completed by their sum. */
export const traceOf = (m, i) => completeTrace(partialOf(m, i));
/** `indexOf m et`: read a colour list back into an index (a c0 digit counts as 0). */
export const indexOf = (m, et) =>
  range(m).reduce((acc, k) => acc + digitOfColour(et[k] ?? C0) * 3 ** k, 0);

/** The index space for a ring of size n: 3^(n-1) slots, not all of them ring traces. */
export const indexSpace = (n) => 3 ** (n - 1);
/** Trace i of a ring of size n is a ring trace exactly when its closing colour is nonzero. */
export const isRingTraceIndex = (n, i) => sum(partialOf(n - 1, i)) !== C0;

/** A set of trace indices as one natural number with 3^(n-1) bits (a BigInt here). */
export const maskOf = (idxs) => idxs.reduce((m, i) => m | (1n << BigInt(i)), 0n);
export const maskHas = (mask, i) => ((mask >> BigInt(i)) & 1n) === 1n;
export const maskBits = (mask, width) => range(width).filter((i) => maskHas(mask, i));
export const popCount = (mask) => { let n = 0; for (let m = mask; m > 0n; m >>= 1n) if (m & 1n) n++; return n; };
/** The mask of every index that really is a ring trace. */
export const ringTraceMask = (n) => maskOf(range(indexSpace(n)).filter((i) => isRingTraceIndex(n, i)));
