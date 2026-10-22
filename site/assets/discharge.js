// Discharging: Euler's formula as a charge count.
//
// 4ct/FourColor/Discharge.lean works on the *faces* of a planar plain cubic hypermap:
// `Hypermap.dscore` gives the face of a dart the charge `60 - 10 * arity` plus the net
// transfer across its darts, thirty-two local patterns (`drule1`…`drule32`, listed with
// multiplicity as the 38 entries of `baseDrules` and mirrored into the 71 of `theDrules`)
// move one unit at a time, and `Hypermap.sum_dscore_transversal` proves the total is
// `120` — "Euler's formula in disguise". `Hypermap.posz_dscore` then extracts a positively
// charged face.
//
// This module works in the dual picture — the *vertices* of a triangulation of the sphere,
// with charge `6 - degree` summing to `12`. That is the same statement scaled by ten:
// for a triangulation E = 3V - 6, so Σ (6 - deg v) = 6V - 2E = 12. The transfer rule
// offered here is a one-line textbook rule and is NOT `theDrules`; `rule: "none"` shows the
// charges before any transfer.

import { POLYHEDRA, graphOfFaces, stellate } from "./layout.js";

/** A triangulation from an oriented face list: degrees and charges. */
export function triangulation(faces) {
  const g = graphOfFaces(faces);
  const degree = g.nbrs.map((ns) => ns.length);
  return { faces, ...g, degree, charge: degree.map((d) => 6 - d) };
}
export const isTriangulation = (T) => T.faces.every((f) => f.length === 3);
/** Σ (6 - deg v) over a triangulation of the sphere. Euler forces 12. */
export const totalCharge = (T) => T.charge.reduce((a, b) => a + b, 0);
/** The same count done through Euler's formula, for comparison. */
export const eulerCharge = (T) => 6 * T.n - 2 * T.edges.length;

/** The illustrative rule: every degree-5 vertex sends 1/5 of a unit to each neighbour of
 *  degree 7 or more. Charges are kept as fifths so the arithmetic stays exact. */
export function discharge(T, rule = "simple") {
  const fifths = T.charge.map((c) => 5 * c);
  const moves = [];
  if (rule === "simple") {
    for (let v = 0; v < T.n; v++) {
      if (T.degree[v] !== 5) continue;
      for (const w of T.nbrs[v]) {
        if (T.degree[w] < 7) continue;
        fifths[v] -= 1; fifths[w] += 1; moves.push([v, w]);
      }
    }
  }
  return { fifths, moves, after: fifths.map((f) => f / 5),
    positive: fifths.map((f, v) => (f > 0 ? v : -1)).filter((v) => v >= 0) };
}

/** A random triangulation: put a new vertex in `k` random faces of the seed and join it to
 *  that face's corners. Every stellation keeps the total charge at 12. */
export function randomTriangulation(seed = POLYHEDRA.icosahedron, k = 4, rnd = Math.random) {
  let faces = seed.map((f) => [...f]);
  for (let i = 0; i < k; i++) {
    const fi = Math.floor(rnd() * faces.length);
    faces = stellate(faces, [fi]);
  }
  return triangulation(faces);
}

export const PRESETS = {
  icosahedron: { faces: POLYHEDRA.icosahedron, note: "twelve vertices of degree five: each carries charge +1, and 12 × 1 = 12" },
  pentakis: { faces: POLYHEDRA.pentakis, note: "the pentakis dodecahedron: twelve degree-5 vertices at +1 and twenty degree-6 vertices at 0" },
  random: { faces: null, note: "a triangulation grown by stellating random faces; the total charge stays 12 however it grows" },
};
export function preset(name, rnd = Math.random) {
  if (name === "random") return randomTriangulation(POLYHEDRA.icosahedron, 4, rnd);
  return triangulation((PRESETS[name] || PRESETS.icosahedron).faces);
}
