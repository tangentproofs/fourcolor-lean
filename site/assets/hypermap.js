// Hypermaps: the combinatorial maps of 4ct/FourColor/Hypermap.lean, with the geometric
// notions of FourColor/Geometry.lean and the colourings of FourColor/Coloring.lean.
//
// A hypermap is three permutations of a finite set of *darts* with
//     node * face * edge = 1        (Hypermap.node_face_edge)
// where `(f * g) x = f (g x)`, so the identity reads `node (face (edge x)) = x`
// (`Hypermap.edgeK`). Giving any two of the three determines the third.
//
// Permutations are arrays: `p[x]` is the image of dart `x`.

import { COLORS, add } from "./traces.js";
import { graphOfFaces } from "./layout.js";

const range = (n) => [...Array(n).keys()];

export const idPerm = (n) => range(n);
/** `(f * g) x = f (g x)`, Mathlib's composition order for `Equiv.Perm`. */
export const compose = (f, g) => g.map((gx) => f[gx]);
export const inverse = (f) => { const r = Array(f.length); f.forEach((y, x) => { r[y] = x; }); return r; };
export const isPerm = (f) => { const s = new Set(f); return s.size === f.length && f.every((y) => Number.isInteger(y) && y >= 0 && y < f.length); };

export function permFromCycles(n, cycles) {
  const p = idPerm(n);
  for (const c of cycles) c.forEach((x, i) => { p[x] = c[(i + 1) % c.length]; });
  return p;
}

/** The orbits of a permutation, fixed points included — what `cycleCount` counts. */
export function cyclesOf(f) {
  const seen = new Array(f.length).fill(false), out = [];
  for (let x = 0; x < f.length; x++) {
    if (seen[x]) continue;
    const c = [];
    for (let y = x; !seen[y]; y = f[y]) { seen[y] = true; c.push(y); }
    out.push(c);
  }
  return out;
}
/** `cycleCount f = Nat.card (Quotient (SameCycle.setoid f))` (FourColor/Perm.lean). */
export const cycleCount = (f) => cyclesOf(f).length;
/** The orbit of one dart, starting at it (`orbitList`). */
export function orbit(f, x) { const c = [x]; for (let y = f[x]; y !== x; y = f[y]) c.push(y); return c; }
/** A map from dart to the index of its orbit. */
export function orbitIndex(f) {
  const idx = new Array(f.length).fill(-1);
  cyclesOf(f).forEach((c, i) => c.forEach((x) => { idx[x] = i; }));
  return idx;
}
export const sameCycle = (f, x, y) => orbit(f, x).includes(y);

/** Build a hypermap from any two of the three permutations; the third is forced. */
export function mk({ edge, node, face }) {
  const given = [edge, node, face].filter(Boolean);
  if (given.length < 2) throw new Error("give at least two of edge, node, face");
  const n = given[0].length;
  for (const p of given) {
    if (p.length !== n) throw new Error("the permutations must act on the same darts");
    if (!isPerm(p)) throw new Error("not a permutation of 0…" + (n - 1));
  }
  // node * face * edge = 1
  if (!edge) edge = inverse(compose(node, face));
  else if (!node) node = inverse(compose(face, edge));
  else if (!face) face = compose(inverse(node), inverse(edge));
  return { n, darts: range(n), edge, node, face };
}

/** The defining identity, checked dart by dart. */
export const relationHolds = (H) => H.darts.every((x) => H.node[H.face[H.edge[x]]] === x);
export const relationWitness = (H) => H.darts.find((x) => H.node[H.face[H.edge[x]]] !== x) ?? null;

/** `GLink x y`: y is the image of x under one of the three permutations. */
export const glink = (H, x) => [H.edge[x], H.node[x], H.face[x]];

/** `compCount`: the number of GLink-components. */
export function compCount(H) {
  const p = range(H.n);
  const find = (x) => (p[x] === x ? x : (p[x] = find(p[x])));
  const join = (x, y) => { const a = find(x), b = find(y); if (a !== b) p[a] = b; };
  for (const x of H.darts) for (const y of glink(H, x)) join(x, y);
  return new Set(H.darts.map(find)).size;
}
/** `components`: the darts grouped by component. */
export function components(H) {
  const p = range(H.n);
  const find = (x) => (p[x] === x ? x : (p[x] = find(p[x])));
  const join = (x, y) => { const a = find(x), b = find(y); if (a !== b) p[a] = b; };
  for (const x of H.darts) for (const y of glink(H, x)) join(x, y);
  const byRoot = new Map();
  for (const x of H.darts) { const r = find(x); byRoot.set(r, [...(byRoot.get(r) || []), x]); }
  return [...byRoot.values()];
}
/** `Connected G = (G.compCount = 1)`. */
export const connected = (H) => compCount(H) === 1;

/** `EulerLhs = 2 * compCount + Nat.card D`. */
export const eulerLhs = (H) => 2 * compCount(H) + H.n;
/** `EulerRhs = cycleCount edge + (cycleCount node + cycleCount face)`. */
export const eulerRhs = (H) => cycleCount(H.edge) + cycleCount(H.node) + cycleCount(H.face);
/** `genus = (EulerLhs - EulerRhs) / 2`. The difference is always even and ≥ 0
 *  (`Hypermap.evenGenus`, proved in the Jordan development). */
export const genus = (H) => (eulerLhs(H) - eulerRhs(H)) / 2;
/** `Planar G = (G.genus = 0)`. */
export const planar = (H) => genus(H) === 0;

/** `Plain`: `edge` is a fixed-point-free involution — every edge has exactly two darts. */
export const plain = (H) => H.darts.every((x) => H.edge[H.edge[x]] === x && H.edge[x] !== x);
/** `Cubic`: `node` has order three everywhere — every node has exactly three darts. */
export const cubic = (H) => H.darts.every((x) => H.node[H.node[H.node[x]]] === x && H.node[x] !== x);
/** `arity x = minimalPeriod face x`: the number of darts in the face of x. */
export const arity = (H, x) => orbit(H.face, x).length;
/** `Pentagonal`: `∀ x, 4 < arity x`. */
export const pentagonal = (H) => H.darts.every((x) => arity(H, x) > 4);
/** `Bridgeless`: no face contains both ends of an E-link. */
export const bridgeless = (H) => H.darts.every((x) => !sameCycle(H.face, x, H.edge[x]));
/** `Loopless`: no node contains both ends of an E-link. */
export const loopless = (H) => H.darts.every((x) => !sameCycle(H.node, x, H.edge[x]));

/** The special Euler formula for plain cubic connected hypermaps
 *  (`Hypermap.cubic_Euler`): planar ↔ 6·#faces = #darts + 12. */
export const cubicEulerRhs = (H) => H.n + 12;
export const cubicEulerLhs = (H) => 6 * cycleCount(H.face);

/** `Coloring k`: one colour per face (`k (face x) = k x`) that differs across every
 *  E-link (`k (edge x) ≠ k x`). A colouring is therefore a colour per face orbit such
 *  that no dart and its edge-image share one. Returns the list of face-orbit colourings. */
export function coloringsOfFaces(H, k = 4, limit = Infinity) {
  const fi = orbitIndex(H.face), nf = cycleCount(H.face);
  // constraints between face orbits
  const conflict = new Set();
  for (const x of H.darts) { const a = fi[x], b = fi[H.edge[x]]; conflict.add(a < b ? `${a}-${b}` : `${b}-${a}`); }
  const pairs = [...conflict].map((s) => s.split("-").map(Number));
  // a face orbit in conflict with itself can never be coloured (a bridge)
  if (pairs.some(([a, b]) => a === b)) return [];
  const nbr = range(nf).map(() => []);
  for (const [a, b] of pairs) { nbr[a].push(b); nbr[b].push(a); }
  const out = [], col = new Array(nf).fill(-1);
  const go = (i) => {
    if (out.length >= limit) return;
    if (i === nf) { out.push([...col]); return; }
    for (let c = 0; c < k; c++) {
      if (nbr[i].some((j) => j < i && col[j] === c)) continue;
      col[i] = c; go(i + 1); col[i] = -1;
    }
  };
  go(0);
  return out;
}
/** `FourColorable G = ∃ k, G.Coloring k` — decidable, as `Hypermap.decidableFourColorable`. */
export const colorableWith = (H, k) => coloringsOfFaces(H, k, 1).length > 0;
export const fourColorable = (H) => colorableWith(H, 4);
/** The least number of colours a map colouring needs. */
export const chromaticFaces = (H) => { for (let k = 1; k <= 5; k++) if (colorableWith(H, k)) return k; return null; };
/** Spread a face-orbit colouring back over the darts, as the Lean's `k : D → Color`. */
export const dartColors = (H, faceCol) => { const fi = orbitIndex(H.face); return H.darts.map((x) => faceCol[fi[x]]); };
/** Check a dart colouring really is a `Coloring`. */
export const isColoring = (H, k) => H.darts.every((x) => k[H.face[x]] === k[x] && k[H.edge[x]] !== k[x]);
/** `GraphColoring k`: constant on nodes instead of faces (colouring the dual). */
export const isGraphColoring = (H, k) => H.darts.every((x) => k[H.node[x]] === k[x] && k[H.edge[x]] !== k[x]);

/** `dual`: swaps the roles of node and face (`Hypermap.dual`). */
export const dual = (H) => mk({ edge: inverse(H.edge), node: inverse(H.face), face: inverse(H.node) });

/** The hypermap of an oriented face list (see layout.js): darts are the directed edges,
 *  `face` is "next directed edge in this face", `edge` is reversal, and `node` is forced. */
export function fromFaces(faces) {
  const id = new Map();
  const darts = [];
  for (const f of faces) for (let i = 0; i < f.length; i++) {
    const u = f[i], v = f[(i + 1) % f.length];
    if (id.has(`${u}>${v}`)) throw new Error(`directed edge ${u}>${v} occurs twice`);
    id.set(`${u}>${v}`, darts.length); darts.push([u, v]);
  }
  const n = darts.length;
  const face = new Array(n), edge = new Array(n);
  for (const f of faces) for (let i = 0; i < f.length; i++) {
    const a = id.get(`${f[i]}>${f[(i + 1) % f.length]}`);
    face[a] = id.get(`${f[(i + 1) % f.length]}>${f[(i + 2) % f.length]}`);
  }
  for (const [u, v] of darts) {
    const r = id.get(`${v}>${u}`);
    if (r === undefined) throw new Error(`directed edge ${v}>${u} is missing`);
    edge[id.get(`${u}>${v}`)] = r;
  }
  const H = mk({ edge, face });
  return { ...H, dartPair: darts, faceList: faces, graph: graphOfFaces(faces) };
}

/** Cycle notation, e.g. "(0 1)(2 3)" — the editable form the `hypermap` widget takes. */
export function parseCycles(s, n) {
  const cycles = [...String(s).matchAll(/\(([^)]*)\)/g)].map((m) =>
    m[1].trim().split(/[\s,]+/).filter((t) => t !== "").map(Number));
  for (const c of cycles) for (const x of c) {
    if (!Number.isInteger(x) || x < 0 || x >= n) throw new Error(`dart ${x} is not in 0…${n - 1}`);
  }
  const seen = new Set();
  for (const c of cycles) for (const x of c) { if (seen.has(x)) throw new Error(`dart ${x} occurs twice`); seen.add(x); }
  return cycles;
}
export const showCycles = (f) => cyclesOf(f).map((c) => `(${c.join(" ")})`).join("");

/** Everything the `hypermap` widget reports, in one place. */
export function describe(H) {
  const e = cycleCount(H.edge), nd = cycleCount(H.node), fc = cycleCount(H.face);
  return {
    darts: H.n, edges: e, nodes: nd, faces: fc, comps: compCount(H),
    eulerLhs: eulerLhs(H), eulerRhs: eulerRhs(H), genus: genus(H), planar: planar(H),
    connected: connected(H), plain: plain(H), cubic: cubic(H), bridgeless: bridgeless(H),
    relation: relationHolds(H), chromatic: chromaticFaces(H),
  };
}

export const PRESETS = {
  triangle: { faces: [[0, 1, 2], [2, 1, 0]], note: "a triangle on the sphere: 3 nodes, 3 edges, 2 faces" },
  "square-2faces": { faces: [[0, 1, 2, 3], [3, 2, 1, 0]], note: "a square on the sphere: two faces, inside and outside" },
  tetrahedron: { faces: [[0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 3, 2]], note: "K4: plain, cubic, planar; four pairwise adjacent faces" },
  cube: { faces: [[0, 3, 2, 1], [4, 5, 6, 7], [0, 1, 5, 4], [1, 2, 6, 5], [2, 3, 7, 6], [3, 0, 4, 7]], note: "the cube: plain, cubic, planar" },
  // Two loops at one node with the commutator as its single face: genus 1.
  torus: { edge: [[0, 1], [2, 3]], node: [[0, 2, 1, 3]], n: 4, note: "two loops at one node on a torus: genus 1, so not Planar" },
  custom: { edge: [[0, 1], [2, 3], [4, 5]], node: [[0, 5], [1, 2], [3, 4]], n: 6, note: "edit the cycles" },
};

/** Build a preset into a hypermap. */
export function preset(name) {
  const p = PRESETS[name] || PRESETS.triangle;
  if (p.faces) return fromFaces(p.faces);
  return mk({ edge: permFromCycles(p.n, p.edge), node: permFromCycles(p.n, p.node) });
}
