// Tait's correspondence and Kempe chains on a cubic planar map.
//
// Mirrors the colour algebra of 4ct/FourColor/Color.lean and the colouring conditions of
// 4ct/FourColor/Coloring.lean (`Hypermap.Coloring`: one colour per face, different across
// every E-link). A *cubic* map (`Hypermap.Cubic`, FourColor/Geometry.lean) has three darts
// per node, so three edges meet at every node.
//
// Tait: given a map colouring k with colours in the Klein four-group `Color`, give each
// edge the sum of the colours of the two faces it separates. That sum is nonzero because
// the faces differ, and at a node the three sums are distinct and add to zero. The Lean
// development uses the same sums, under the name `trace` (Color.lean): the trace of a ring
// colouring is the list of sums of adjacent face colours.

import { COLORS, NONZERO, add, sum } from "./traces.js";
import { graphOfFaces, edgeFaces, POLYHEDRA } from "./layout.js";

const key = (u, v) => (u < v ? `${u}-${v}` : `${v}-${u}`);

/** A cubic map, built from an oriented face list (see layout.js). */
export function cubicMap(faces) {
  const g = graphOfFaces(faces);
  const ef = edgeFaces(faces);
  const edges = g.edges.map(([u, v], i) => ({ i, u, v, faces: ef.get(key(u, v)) }));
  const edgeAt = new Map(edges.map((e) => [key(e.u, e.v), e.i]));
  const vertEdges = g.nbrs.map((ns, v) => ns.map((w) => edgeAt.get(key(v, w))));
  // two faces are adjacent when some edge separates them
  const faceNbrs = faces.map(() => new Set());
  for (const e of edges) { faceNbrs[e.faces[0]].add(e.faces[1]); faceNbrs[e.faces[1]].add(e.faces[0]); }
  return { faces, nVerts: g.n, nFaces: faces.length, edges, vertEdges, edgeAt,
    faceNbrs: faceNbrs.map((s) => [...s]), nbrs: g.nbrs };
}

export const isCubic = (M) => M.vertEdges.every((es) => es.length === 3);

/** Proper face colourings with `k` of the four colours, as arrays face → colour. */
export function faceColorings(M, k = 4, limit = Infinity) {
  const out = [], col = new Array(M.nFaces).fill(-1);
  const go = (i) => {
    if (out.length >= limit) return;
    if (i === M.nFaces) { out.push([...col]); return; }
    for (let c = 0; c < k; c++) {
      if (M.faceNbrs[i].some((j) => j < i && col[j] === c)) continue;
      col[i] = c; go(i + 1); col[i] = -1;
    }
  };
  go(0);
  return out;
}
export const isProperFaceColoring = (M, fc) => M.edges.every((e) => fc[e.faces[0]] !== fc[e.faces[1]]);

/** Tait: the edge colour is the sum of the two face colours it separates. */
export const taitEdgeColors = (M, fc) => M.edges.map((e) => add(fc[e.faces[0]], fc[e.faces[1]]));

/** A proper 3-edge-colouring: no edge gets c0, and the three edges at a node differ. */
export function edgeColoringProblem(M, ec) {
  for (const e of M.edges) if (ec[e.i] === 0) return `edge ${e.u}–${e.v} has colour c0`;
  for (let v = 0; v < M.nVerts; v++) {
    const cs = M.vertEdges[v].map((i) => ec[i]);
    if (new Set(cs).size !== cs.length) return `node ${v} repeats a colour`;
  }
  return null;
}
export const isProperEdgeColoring = (M, ec) => edgeColoringProblem(M, ec) === null;
/** At a node of a cubic map the three edge colours sum to zero. */
export const nodeSums = (M, ec) => M.vertEdges.map((es) => sum(es.map((i) => ec[i])));

/** Recover a face colouring from a proper 3-edge-colouring: walk the face adjacency graph
 *  adding edge colours. Returns null when the edge colouring does not come from one. */
export function facesFromEdges(M, ec) {
  const fc = new Array(M.nFaces).fill(-1);
  fc[0] = 0;
  const stack = [0];
  while (stack.length) {
    const f = stack.pop();
    for (const e of M.edges) {
      if (!e.faces.includes(f)) continue;
      const g = e.faces[0] === f ? e.faces[1] : e.faces[0];
      const want = add(fc[f], ec[e.i]);
      if (fc[g] === -1) { fc[g] = want; stack.push(g); }
      else if (fc[g] !== want) return null;
    }
  }
  return fc.includes(-1) ? null : fc;
}

/** The Kempe chains of an edge colouring for the colour pair {a,b}: the components of the
 *  subgraph of edges coloured a or b. In a cubic map every node has exactly one a-edge and
 *  one b-edge, so each chain is a cycle. */
export function edgeChains(M, ec, a, b) {
  const picked = M.edges.filter((e) => ec[e.i] === a || ec[e.i] === b);
  const comp = new Map(picked.map((e) => [e.i, e.i]));
  const find = (x) => (comp.get(x) === x ? x : (comp.set(x, find(comp.get(x))), comp.get(x)));
  for (let v = 0; v < M.nVerts; v++) {
    const es = M.vertEdges[v].filter((i) => comp.has(i));
    for (let j = 1; j < es.length; j++) { const p = find(es[0]), q = find(es[j]); if (p !== q) comp.set(p, q); }
  }
  const byRoot = new Map();
  for (const e of picked) { const r = find(e.i); byRoot.set(r, [...(byRoot.get(r) || []), e.i]); }
  return [...byRoot.values()];
}
/** Swap the two colours along one chain. Kempe's observation: the result is still proper. */
export const swapChain = (ec, chain, a, b) =>
  ec.map((c, i) => (chain.includes(i) ? (c === a ? b : c === b ? a : c) : c));

/** The Kempe chains of a *face* colouring for {a,b}: components of the subgraph of faces
 *  coloured a or b in the face adjacency graph. */
export function faceChains(M, fc, a, b) {
  const picked = fc.map((c, f) => (c === a || c === b ? f : -1)).filter((f) => f >= 0);
  const inSet = new Set(picked);
  const seen = new Set(), out = [];
  for (const f of picked) {
    if (seen.has(f)) continue;
    const comp = [], stack = [f];
    seen.add(f);
    while (stack.length) {
      const g = stack.pop(); comp.push(g);
      for (const h of M.faceNbrs[g]) if (inSet.has(h) && !seen.has(h)) { seen.add(h); stack.push(h); }
    }
    out.push(comp.sort((x, y) => x - y));
  }
  return out;
}
export const swapFaceChain = (fc, chain, a, b) =>
  fc.map((c, f) => (chain.includes(f) ? (c === a ? b : c === b ? a : c) : c));

export const COLOR_PAIRS = [[1, 2], [1, 3], [2, 3], [0, 1], [0, 2], [0, 3]];

export const PRESETS = {
  tetrahedron: { faces: POLYHEDRA.tetrahedron, note: "four faces, pairwise adjacent: every 4-colouring uses all four colours (there are 24, one per permutation)" },
  cube: { faces: POLYHEDRA.cube, note: "six faces; three colours already suffice" },
  prism5: { faces: POLYHEDRA.prism5, note: "two pentagons and five squares: the odd ring forces a fourth colour" },
  dodecahedron: { faces: POLYHEDRA.dodecahedron, note: "twelve pentagons; thirty edges to colour" },
};
export const preset = (name) => cubicMap((PRESETS[name] || PRESETS.tetrahedron).faces);
