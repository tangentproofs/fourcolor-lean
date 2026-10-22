// Plane maps: the statement-level notions of 4ct/FourColor/RealPlane.lean, in two small
// decidable models.
//
//  * `grid*`   — a map whose regions are sets of unit cells of a square grid. Two regions are
//                `Adjacent` when some point of their common border lies in the closure of at
//                most two regions (`notCorner`). A shared *edge* always supplies one; a bare
//                lattice point supplies one only when no third region closes on it. So the
//                diagonal pairs of a checkerboard, where four regions meet at one point, are
//                NOT `Adjacent`.
//  * `cells*`  — regions that are unions of cells of the arrangement of finitely many
//                vertical and horizontal lines. On such regions `IsOpenRegion`,
//                `regionClosure` and `IsConnectedRegion` are exactly computable, which is
//                what the `region-lab` widget shows.
//
// Both are models, not the Lean: the Lean quantifies over all regions of ℝ².

const range = (n) => [...Array(n).keys()];

// ================================================================= grid maps
// A grid map is { w, h, cells } with cells[row * w + col] a region name or null
// (null = not covered by the map, i.e. outside `cover m`).

export const at = (g, c, r) => (c < 0 || r < 0 || c >= g.w || r >= g.h ? null : g.cells[r * g.w + c]);
export const setAt = (g, c, r, v) => { const cells = [...g.cells]; cells[r * g.w + c] = v; return { ...g, cells }; };
export const regionsOf = (g) => [...new Set(g.cells.filter((x) => x != null))].sort();
export const cellsOf = (g, id) => { const out = []; for (let r = 0; r < g.h; r++) for (let c = 0; c < g.w; c++) if (at(g, c, r) === id) out.push([c, r]); return out; };

/** `IsConnectedRegion`, for grid regions: the cells are joined through shared edges.
 *  (Two cells meeting at a corner only do not make a connected region: the union of two
 *  closed squares meeting at a point *is* connected, but the open region they stand for
 *  here — their interiors — is not.) */
export function regionConnected(g, id) {
  const cs = cellsOf(g, id);
  if (cs.length <= 1) return true;
  const key = ([c, r]) => `${c},${r}`;
  const want = new Set(cs.map(key));
  const seen = new Set([key(cs[0])]);
  const stack = [cs[0]];
  while (stack.length) {
    const [c, r] = stack.pop();
    for (const [dc, dr] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const k = `${c + dc},${r + dr}`;
      if (want.has(k) && !seen.has(k)) { seen.add(k); stack.push([c + dc, r + dr]); }
    }
  }
  return seen.size === cs.length;
}

/** The number of unit border segments shared by two regions. The interior of such a segment
 *  lies in the closure of exactly these two regions, so it is a point of
 *  `notCorner ∩ border` and the two regions are `Adjacent`. */
export function sharedEdges(g, a, b) {
  let n = 0;
  for (let r = 0; r < g.h; r++) for (let c = 0; c < g.w; c++) {
    if (at(g, c, r) !== a) continue;
    if (at(g, c + 1, r) === b) n++;
    if (at(g, c, r + 1) === b) n++;
    if (at(g, c - 1, r) === b) n++;
    if (at(g, c, r - 1) === b) n++;
  }
  return n;
}
/** Do the two regions share a lattice point that lies in the closure of at most two regions?
 *  `notCorner m` is exactly "at most two regions close on this point" (RealPlane.lean), so
 *  such a point makes the regions `Adjacent` even when they share no border segment: two
 *  cells meeting corner to corner with nothing else around them *are* adjacent. */
export function touchAtNotCorner(g, a, b) {
  for (let r = 0; r <= g.h; r++) for (let c = 0; c <= g.w; c++) {
    const q = new Set([at(g, c - 1, r - 1), at(g, c, r - 1), at(g, c - 1, r), at(g, c, r)].filter((x) => x != null));
    if (q.size <= 2 && q.has(a) && q.has(b)) return true;
  }
  return false;
}
/** `Adjacent m z₁ z₂`: distinct regions with a border point in `notCorner`. */
export const adjacent = (g, a, b) => a !== b && (sharedEdges(g, a, b) > 0 || touchAtNotCorner(g, a, b));

/** Pairs of distinct regions that touch at a lattice point and are still not `Adjacent`:
 *  every point they share has a third region closing on it, so none of them is in
 *  `notCorner`. */
export function cornerOnlyPairs(g) {
  const out = new Set();
  for (let r = 1; r < g.h; r++) for (let c = 1; c < g.w; c++) {
    const q = [at(g, c - 1, r - 1), at(g, c, r - 1), at(g, c - 1, r), at(g, c, r)];
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
      const a = q[i], b = q[j];
      if (a == null || b == null || a === b) continue;
      if (!adjacent(g, a, b)) out.add(a < b ? `${a}|${b}` : `${b}|${a}`);
    }
  }
  return [...out].map((s) => s.split("|"));
}

/** Lattice points in the closure of three or more regions: `notCorner`'s complement.
 *  `cornerMap m z` keeps the regions whose closure contains z, and `notCorner` is the
 *  points where at most two of them remain. */
export function corners(g) {
  const out = [];
  for (let r = 0; r <= g.h; r++) for (let c = 0; c <= g.w; c++) {
    const q = [at(g, c - 1, r - 1), at(g, c, r - 1), at(g, c - 1, r), at(g, c, r)].filter((x) => x != null);
    const k = new Set(q).size;
    if (k >= 3) out.push({ x: c, y: r, regions: [...new Set(q)].sort() });
  }
  return out;
}

export function adjacencyPairs(g) {
  const rs = regionsOf(g), out = [];
  for (let i = 0; i < rs.length; i++) for (let j = i + 1; j < rs.length; j++) if (adjacent(g, rs[i], rs[j])) out.push([rs[i], rs[j]]);
  return out;
}

/** A `ColorableWith k` search: a colour per region, different on adjacent regions.
 *  Returns a map region → colour index, or null. */
export function colorSearch(g, k) {
  const rs = regionsOf(g);
  const nbr = new Map(rs.map((a) => [a, rs.filter((b) => b !== a && adjacent(g, a, b))]));
  const col = new Map();
  const go = (i) => {
    if (i === rs.length) return true;
    const a = rs[i];
    for (let c = 0; c < k; c++) {
      if (nbr.get(a).some((b) => col.get(b) === c)) continue;
      col.set(a, c);
      if (go(i + 1)) return true;
      col.delete(a);
    }
    return false;
  };
  return go(0) ? Object.fromEntries(col) : null;
}
/** The least number of colours this map needs. */
export const chromatic = (g) => { for (let k = 1; k <= 6; k++) if (colorSearch(g, k)) return k; return null; };
/** Is a hand-made colouring proper? */
export const colorValid = (g, col) => adjacencyPairs(g).every(([a, b]) => col[a] == null || col[b] == null || col[a] !== col[b]);

const grid = (rows) => ({ w: rows[0].trim().split(/\s+/).length, h: rows.length,
  cells: rows.flatMap((r) => r.trim().split(/\s+/).map((t) => (t === "." ? null : t))) });

export const GRID_PRESETS = {
  // Four square regions meeting at one point: the diagonal pairs share only that corner,
  // and all four regions close in on it, so it is not in `notCorner`.
  checkerboard: { grid: grid(["A A B B", "A A B B", "C C D D", "C C D D"]),
    note: "A and D meet only at the centre point, and all four regions close in on it, so it is not in notCorner and they are not Adjacent; two colours are enough." },
  // The four regions of FourColor/Nonvacuity.lean: the unit square, the strip to its right,
  // the quadrant above, and the complement of the closed first quadrant.
  nonvacuity: { grid: grid(["D C C C", "D C C C", "D A B B", "D D D D"]),
    note: "RA, RB, RC, RD of FourColor/Nonvacuity.lean: pairwise adjacent, so four colours are needed and the theorem is not vacuous." },
  // A central region ringed by five others: the odd ring needs three, the hub a fourth.
  wheel5: { grid: grid(["A A A A A", "E A A A B", "E E X B B", "E E X C C", "E D D C C", "D D D D C"]),
    note: "X is ringed by five regions; an odd ring needs three colours, so the hub needs a fourth." },
  // Six regions around a hole: regions across the hole are not adjacent.
  ring: { grid: grid(["A A B B", "F . . C", "F . . C", "E E D D"]),
    note: "the centre is not covered by the map; A and D are not adjacent, so two colours are enough." },
  // One region in two pieces: this particular map is a K5, so it needs five colours. Allowing
  // every country two pieces is Heawood's empire problem, where twelve colours are necessary
  // and sufficient; `SimpleMap` allows none of it.
  islands: { grid: grid([
    "B B B B B B B",
    "B B B B B B B",
    "C C A E A D D",
    "C C A A A D D",
    "C C C D D D D",
    "C C E D D D D"]),
    note: "E is in two pieces, so it is not a connected region; these five regions are then pairwise adjacent and need five colours. (With two pieces allowed per country in general, twelve colours are needed in the worst case and twelve always suffice — Heawood's empire problem. SimpleMap rules all of it out by requiring IsConnectedRegion.)" },
  blank: { grid: { w: 8, h: 6, cells: new Array(48).fill(null) },
    note: "click a cell to paint a region" },
};

export const presetGrid = (name) => {
  const p = GRID_PRESETS[name] || GRID_PRESETS.checkerboard;
  return { ...p.grid, cells: [...p.grid.cells], note: p.note };
};

// ================================================================= cell-complex regions
// The arrangement of the vertical lines x = xs[i] and the horizontal lines y = ys[j] cuts
// the plane into cells: for each coordinate, index 2k is the open interval left of xs[k]
// (index 2·len is the interval to the right of the last line) and index 2k+1 is the line
// itself. A cell is a pair of indices; its dimension is the number of interval indices.
// Every region defined by `<` and `≤` comparisons with these lines is a union of cells, and
// on such unions openness, closure and connectedness are decided by cell incidence alone.

export const cellDim = (j) => (j % 2 === 0 ? 1 : 0);
/** A sample point of a one-dimensional index, given the line positions. */
export function cellPoint(j, lines) {
  if (j % 2 === 1) return lines[(j - 1) / 2];
  const k = j / 2;
  if (k === 0) return lines[0] - 1;
  if (k === lines.length) return lines[lines.length - 1] + 1;
  return (lines[k - 1] + lines[k]) / 2;
}
/** Index `j` lies in the closure of index `k`: equal, or an endpoint of the interval `k`. */
export const inClosure1 = (j, k) => j === k || (k % 2 === 0 && (j === k - 1 || j === k + 1));

export function complex(xs, ys) {
  const nx = 2 * xs.length + 1, ny = 2 * ys.length + 1;
  const cells = [];
  for (let i = 0; i < nx; i++) for (let j = 0; j < ny; j++)
    cells.push({ i, j, dim: cellDim(i) + cellDim(j), x: cellPoint(i, xs), y: cellPoint(j, ys) });
  return { xs, ys, nx, ny, cells, key: (c) => `${c.i},${c.j}` };
}
/** The cells a region (a predicate on points) occupies. */
export const cellsIn = (K, member) => K.cells.filter((c) => member(c.x, c.y));
/** Cell `c` is in the closure of cell `d`. */
export const cellInClosure = (c, d) => inClosure1(c.i, d.i) && inClosure1(c.j, d.j);

/** `IsOpenRegion`: every point of the region has a rectangle neighbourhood inside it.
 *  For a union of cells that says: no cell of the region is in the closure of a cell
 *  outside it. Returns null when open, or a witness cell otherwise. */
export function openWitness(K, inSet) {
  const has = new Set(inSet.map(K.key));
  for (const c of inSet) for (const d of K.cells) if (!has.has(K.key(d)) && cellInClosure(c, d)) return { cell: c, outside: d };
  return null;
}
export const isOpenCells = (K, inSet) => openWitness(K, inSet) === null;

/** `regionClosure`: the cells whose closure meets the region — equivalently, the cells
 *  lying in the closure of some cell of the region. */
export const closureCells = (K, inSet) => K.cells.filter((c) => inSet.some((d) => cellInClosure(c, d)));

/** `IsConnectedRegion`, for a union of cells: the incidence graph is connected. */
export function cellComponents(K, inSet) {
  const idx = new Map(inSet.map((c, i) => [K.key(c), i]));
  const p = range(inSet.length);
  const find = (x) => (p[x] === x ? x : (p[x] = find(p[x])));
  const join = (x, y) => { const a = find(x), b = find(y); if (a !== b) p[a] = b; };
  for (let a = 0; a < inSet.length; a++) for (let b = a + 1; b < inSet.length; b++)
    if (cellInClosure(inSet[a], inSet[b]) || cellInClosure(inSet[b], inSet[a])) join(a, b);
  const g = new Map();
  inSet.forEach((c, i) => { const r = find(i); g.set(r, [...(g.get(r) || []), c]); });
  return [...g.values()];
}
export const isConnectedCells = (K, inSet) => inSet.length === 0 || cellComponents(K, inSet).length === 1;

/** `border m z1 z2 = regionClosure (m z1) ∩ regionClosure (m z2)`. */
export function borderCells(K, a, b) {
  const kb = new Set(closureCells(K, b).map(K.key));
  return closureCells(K, a).filter((c) => kb.has(K.key(c)));
}
/** How many of the given regions have a cell in their closure: `cornerMap m z` counted.
 *  `notCorner m` is where this is at most two. */
export const closureCount = (K, regions, c) =>
  regions.filter((rs) => closureCells(K, rs).some((d) => K.key(d) === K.key(c))).length;

const sq = (x0, x1, y0, y1, ox = true, oy = true) => (x, y) =>
  (ox ? x > x0 && x < x1 : x >= x0 && x <= x1) && (oy ? y > y0 && y < y1 : y >= y0 && y <= y1);

export const REGION_PRESETS = {
  "open-square": { xs: [0, 1], ys: [0, 1], regions: [{ name: "R", f: sq(0, 1, 0, 1) }],
    note: "(0,1) × (0,1): open and connected, the kind of region SimpleMap allows." },
  "closed-square": { xs: [0, 1], ys: [0, 1], regions: [{ name: "R", f: sq(0, 1, 0, 1, false, false) }],
    note: "[0,1] × [0,1]: a boundary point has no rectangle neighbourhood inside R, so it is not IsOpenRegion." },
  "half-open-square": { xs: [0, 1], ys: [0, 1], regions: [{ name: "R", f: (x, y) => x >= 0 && x < 1 && y > 0 && y < 1 }],
    note: "[0,1) × (0,1): one closed edge is already enough to fail IsOpenRegion." },
  "punctured-square": { xs: [0, 0.5, 1], ys: [0, 0.5, 1],
    regions: [{ name: "R", f: (x, y) => x > 0 && x < 1 && y > 0 && y < 1 && !(x === 0.5 && y === 0.5) }],
    note: "the open square minus its centre: still open, and still connected." },
  "two-squares": { xs: [0, 1, 2, 3], ys: [0, 1],
    regions: [{ name: "R", f: (x, y) => (sq(0, 1, 0, 1)(x, y) || sq(2, 3, 0, 1)(x, y)) }],
    note: "two disjoint open squares as one region: open, but not IsConnectedRegion." },
  "touching-squares": { xs: [0, 1, 2], ys: [0, 1],
    regions: [{ name: "R1", f: sq(0, 1, 0, 1) }, { name: "R2", f: sq(1, 2, 0, 1) }],
    note: "two open squares sharing an edge: their border is the segment x = 1, and its interior points are not corners." },
  "four-quadrants": { xs: [-1, 0, 1], ys: [-1, 0, 1],
    regions: [{ name: "Q1", f: sq(0, 1, 0, 1) }, { name: "Q2", f: sq(-1, 0, 0, 1) },
      { name: "Q3", f: sq(-1, 0, -1, 0) }, { name: "Q4", f: sq(0, 1, -1, 0) }],
    note: "the origin is in the closure of all four regions, so cornerMap has four regions there and the origin is not in notCorner." },
};

/** Build a region preset: the complex, the cell set of each region, and the derived facts. */
export function presetRegions(name) {
  const p = REGION_PRESETS[name] || REGION_PRESETS["open-square"];
  const K = complex(p.xs, p.ys);
  const regions = p.regions.map((r) => ({ ...r, cells: cellsIn(K, r.f) }));
  return { K, regions, note: p.note, name };
}
