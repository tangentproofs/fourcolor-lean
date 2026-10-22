// The compactness step: from finite maps to arbitrary maps.
//
// Mirrors 4ct/FourColor/Finitize.lean. The plane is covered by countably many scaled grid
// points `stdPoint i = scalePoint s p = (a/2^s, b/2^s)`; because the regions of a
// `SimpleMap` are open, every region contains one (`exists_stdPoint_mem`). `pmap m n`
// restricts the map to the regions met by one of the first n grid points and is a
// `FiniteSimpleMap`, hence colourable by hypothesis. A limit colour for each grid point is
// then chosen by an ultrafilter refining `Filter.atTop`, which makes every finite
// constraint hold at once; `compactness_extension` assembles those into a colouring of m,
// and `fourColorTheorem_of_finite` is the corollary.
//
// Here the map is a finite grid map (see planemap.js), so the "infinite" map is faked: the
// point of the widget is the *shape* of the argument — the growing finite maps, the colour
// of each region jumping around, and the limit picked by pigeonhole. The Lean's enumeration
// order is Mathlib's `Denumerable.ofNat (ℕ × ℤ × ℤ)`; the order below is a different
// bijection, which changes nothing, since only surjectivity is used.

import { at, regionsOf, adjacent, colorSearch } from "./planemap.js";

/** An enumeration of ℕ → (scale, a, b), by diagonals of `s + |a| + |b|`. Surjective onto
 *  the scaled grid points, like the Lean's; the order itself is different and does not
 *  matter, since `exists_stdPoint` only uses surjectivity. */
export function stdIndex(i) {
  const armsOf = (rest) => {
    if (rest === 0) return [[0, 0]];
    const out = [];
    for (let r = 0; r < rest; r++)
      out.push([r, rest - r], [rest - r, -r], [-r, -(rest - r)], [-(rest - r), r]);
    return out;
  };
  for (let d = 0, base = 0; ; d++) {
    for (let s = 0; s <= d; s++) {
      const arms = armsOf(d - s);
      if (i < base + arms.length) { const [a, b] = arms[i - base]; return { s, a, b }; }
      base += arms.length;
    }
  }
}
/** `stdPoint i`, as a point of the plane. */
export const stdPoint = (i) => { const { s, a, b } = stdIndex(i); return [a / 2 ** s, b / 2 ** s]; };

/** Which region of a grid map a point falls in. Grid cell (c,r) covers [c,c+1) × [r,r+1),
 *  with x to the right and y downwards, so the picture matches the SVG. */
export const regionAtPoint = (g, [x, y]) => at(g, Math.floor(x), Math.floor(y));

/** `inPmap m n`: the regions met by one of the first n grid points, in the order they are
 *  first met. The grid points are placed over the map by `place`. */
export function inPmap(g, n, place = (p) => p) {
  const seen = [];
  for (let i = 0; i < n; i++) {
    const r = regionAtPoint(g, place(stdPoint(i)));
    if (r != null && !seen.includes(r)) seen.push(r);
  }
  return seen;
}

/** `pmap m n` as a grid map: the same cells, with every region not yet met removed.
 *  `pmap_apply` of Finitize.lean says the surviving regions are unchanged. */
export const pmap = (g, regions) => ({ ...g, cells: g.cells.map((x) => (regions.includes(x) ? x : null)) });

/** The grid points where a new region of `g` first shows up, plus a couple of steps past
 *  the last one: the levels of `pmap m n` that are worth drawing. */
export function interestingLevels(g, maxPoints = 400, place = (p) => p) {
  const all = regionsOf(g);
  const seen = [], levels = [];
  for (let n = 1; n <= maxPoints; n++) {
    const r = regionAtPoint(g, place(stdPoint(n - 1)));
    if (r != null && !seen.includes(r)) { seen.push(r); levels.push(n); }
    if (seen.length === all.length) break;
  }
  const last = levels[levels.length - 1] || 1;
  return [...levels, last + 1, last + 3];
}

/** The chain of finite maps and a colouring of each. A fresh search per level, so the
 *  colours jump around exactly as the Lean's `c n` may: nothing makes them coherent. */
export function chain(g, ns, k = 4, place = (p) => p) {
  return ns.map((n) => {
    const regions = inPmap(g, n, place);
    const sub = pmap(g, regions);
    const col = regions.length ? colorSearch(sub, k) : {};
    return { n, regions, sub, col, points: [...Array(n).keys()].map((i) => place(stdPoint(i))) };
  });
}

/** The pigeonhole limit: a sub-list of levels on which every region of `regions` keeps the
 *  same colour, found by narrowing one region at a time. This is the finite shadow of the
 *  ultrafilter in `compactness_extension`, which does it for all regions at once. */
export function pigeonholeLimit(levels, regions, k = 4) {
  let cand = levels.filter((l) => regions.every((r) => l.col && l.col[r] != null));
  const limit = {};
  for (const r of regions) {
    if (!cand.length) return { limit: null, levels: [] };
    const buckets = new Map();
    for (const l of cand) { const c = l.col[r]; buckets.set(c, [...(buckets.get(c) || []), l]); }
    let best = null;
    for (const [c, ls] of buckets) if (!best || ls.length > best[1].length) best = [c, ls];
    limit[r] = best[0]; cand = best[1];
  }
  return { limit, levels: cand };
}

/** A limit colouring really is a colouring of the whole map. */
export const limitValid = (g, limit) => {
  if (!limit) return false;
  const rs = regionsOf(g);
  if (rs.some((r) => limit[r] == null)) return false;
  for (let i = 0; i < rs.length; i++) for (let j = i + 1; j < rs.length; j++)
    if (adjacent(g, rs[i], rs[j]) && limit[rs[i]] === limit[rs[j]]) return false;
  return true;
};
