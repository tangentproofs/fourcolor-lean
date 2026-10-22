// Oriented face lists for the polyhedra the widgets use, and a straight-line planar
// drawing for them (Tutte's barycentric embedding).
//
// A *face list* is a list of faces, each a cyclic list of vertices, oriented so that every
// directed edge (u,v) occurs in exactly one face. That is the same data as a hypermap:
// `hypermap.js`'s `fromFaces` turns it into the three permutations of 4ct/FourColor/Hypermap.lean.

const ring = (k, f) => [...Array(k).keys()].map(f);
const mod = (i, k) => ((i % k) + k) % k;

/** A triangle drawn on the sphere: two faces, inside and outside. */
export const TRIANGLE = [[0, 1, 2], [2, 1, 0]];
/** A square on the sphere: four vertices, four edges, two faces. */
export const SQUARE_2FACES = [[0, 1, 2, 3], [3, 2, 1, 0]];

export const TETRAHEDRON = [[0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 3, 2]];

export const CUBE = [
  [0, 3, 2, 1], [4, 5, 6, 7],                       // bottom, top
  [0, 1, 5, 4], [1, 2, 6, 5], [2, 3, 7, 6], [3, 0, 4, 7],
];

/** A pentagonal prism: vertices 0–4 bottom, 5–9 top. */
export const PRISM5 = [
  [0, 4, 3, 2, 1], [5, 6, 7, 8, 9],
  ...ring(5, (i) => [i, mod(i + 1, 5), mod(i + 1, 5) + 5, i + 5]),
];

/** The dodecahedron: top pentagon a=0–4, rings b=5–9 and c=10–14, bottom pentagon e=15–19. */
export const DODECAHEDRON = (() => {
  const a = (i) => mod(i, 5), b = (i) => 5 + mod(i, 5), c = (i) => 10 + mod(i, 5), e = (i) => 15 + mod(i, 5);
  return [
    [a(0), a(1), a(2), a(3), a(4)],
    ...ring(5, (i) => [a(i), b(i), c(i), b(i + 1), a(i + 1)]),
    ...ring(5, (i) => [c(i), e(i), e(i + 1), c(i + 1), b(i + 1)]),
    [e(0), e(4), e(3), e(2), e(1)],
  ];
})();

/** The icosahedron: apex 0, upper ring 1–5, lower ring 6–10, nadir 11. */
export const ICOSAHEDRON = (() => {
  const u = (i) => 1 + mod(i, 5), l = (i) => 6 + mod(i, 5);
  return [
    ...ring(5, (i) => [0, u(i), u(i + 1)]),
    ...ring(5, (i) => [u(i), l(i), u(i + 1)]),
    ...ring(5, (i) => [l(i), l(i + 1), u(i + 1)]),
    ...ring(5, (i) => [11, l(i + 1), l(i)]),
  ];
})();

/** Put a new vertex in every face and join it to that face's corners (a stellation).
 *  Turns any polyhedron into a triangulation; applied to the dodecahedron it gives the
 *  pentakis dodecahedron, whose 12 degree-5 and 20 degree-6 vertices carry total charge 12. */
export function stellate(faces, only = null) {
  const n = 1 + Math.max(...faces.flat());
  const out = [];
  let next = n;
  faces.forEach((f, fi) => {
    if (only && !only.includes(fi)) { out.push(f); return; }
    const c = next++;
    f.forEach((v, j) => out.push([v, f[(j + 1) % f.length], c]));
  });
  return out;
}

export const PENTAKIS = stellate(DODECAHEDRON);

export const POLYHEDRA = {
  triangle: TRIANGLE, "square-2faces": SQUARE_2FACES, tetrahedron: TETRAHEDRON,
  cube: CUBE, prism5: PRISM5, dodecahedron: DODECAHEDRON, icosahedron: ICOSAHEDRON,
  pentakis: PENTAKIS,
};

/** Every directed edge of a face list occurs exactly once: the list is an oriented
 *  embedding, i.e. real face data for a hypermap. */
export function checkFaces(faces) {
  const seen = new Set();
  for (const f of faces) {
    if (f.length < 2) return `face [${f}] is too short`;
    for (let i = 0; i < f.length; i++) {
      const k = `${f[i]}>${f[(i + 1) % f.length]}`;
      if (seen.has(k)) return `directed edge ${k} occurs twice`;
      seen.add(k);
    }
  }
  for (const k of seen) { const [u, v] = k.split(">"); if (!seen.has(`${v}>${u}`)) return `directed edge ${v}>${u} is missing`; }
  return null;
}

/** Undirected edges and the neighbour lists of a face list. */
export function graphOfFaces(faces) {
  const n = 1 + Math.max(...faces.flat());
  const edgeSet = new Map();
  const nbrs = ring(n, () => []);
  for (const f of faces) for (let i = 0; i < f.length; i++) {
    const u = f[i], v = f[(i + 1) % f.length], k = u < v ? `${u}-${v}` : `${v}-${u}`;
    if (!edgeSet.has(k)) { edgeSet.set(k, [Math.min(u, v), Math.max(u, v)]); nbrs[u].push(v); nbrs[v].push(u); }
  }
  return { n, edges: [...edgeSet.values()], nbrs, faces };
}

/** Each undirected edge lies on exactly two faces of an oriented face list. */
export function edgeFaces(faces) {
  const m = new Map();
  faces.forEach((f, fi) => {
    for (let i = 0; i < f.length; i++) {
      const u = f[i], v = f[(i + 1) % f.length], k = u < v ? `${u}-${v}` : `${v}-${u}`;
      m.set(k, [...(m.get(k) || []), fi]);
    }
  });
  return m;
}

/** Tutte's barycentric embedding: pin one face to a circle and iterate every other vertex
 *  to the average of its neighbours. For a 3-connected planar graph this is a crossing-free
 *  straight-line drawing. Purely a drawing aid; nothing in the Lean depends on it. */
export function tutte(nbrs, outer, { iters = 600, r = 1 } = {}) {
  const n = nbrs.length;
  const pos = ring(n, () => [0, 0]);
  const pinned = new Set(outer);
  outer.forEach((v, i) => {
    const t = (-Math.PI / 2) + (2 * Math.PI * i) / outer.length;
    pos[v] = [r * Math.cos(t), r * Math.sin(t)];
  });
  for (let v = 0; v < n; v++) if (!pinned.has(v)) pos[v] = [0, 0];
  for (let it = 0; it < iters; it++) {
    for (let v = 0; v < n; v++) {
      if (pinned.has(v) || !nbrs[v].length) continue;
      let x = 0, y = 0;
      for (const w of nbrs[v]) { x += pos[w][0]; y += pos[w][1]; }
      pos[v] = [x / nbrs[v].length, y / nbrs[v].length];
    }
  }
  return pos;
}

/** Scale a point list into a `size`×`size` box with a margin, y flipped for SVG. */
export function fitBox(pos, size = 300, margin = 22) {
  const xs = pos.map((p) => p[0]), ys = pos.map((p) => p[1]);
  const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
  const s = Math.min((size - 2 * margin) / Math.max(1e-9, x1 - x0), (size - 2 * margin) / Math.max(1e-9, y1 - y0));
  return pos.map(([x, y]) => [margin + (x - x0) * s, size - margin - (y - y0) * s]);
}

/** The face of a face list with the most corners, as the natural outer face for a drawing. */
export const biggestFace = (faces) => faces.reduce((a, b) => (b.length > a.length ? b : a), faces[0]);
