// Tests for the widget logic modules, each assertion keyed to the Lean definition it
// mirrors. Run by `npm test`. No browser: the modules are pure, and `dom.js`/`widgets.js`
// only touch `document` inside their functions.
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as T from "../assets/traces.js";
import * as HM from "../assets/hypermap.js";
import * as PM from "../assets/planemap.js";
import * as KP from "../assets/kempe.js";
import * as RD from "../assets/reduce.js";
import * as DC from "../assets/discharge.js";
import * as CP from "../assets/compactness.js";
import * as L from "../assets/layout.js";
import { stepper, clampStep } from "../assets/dom.js";
import { WIDGET_TYPES } from "../assets/widgets.js";

const SITE = path.dirname(path.dirname(fileURLToPath(import.meta.url)));
let n = 0;
const t = (name, f) => { f(); n++; };
const eq = (a, b, m) => assert.deepEqual(a, b, m);

// ================================================================ Color.lean
t("Color is the Klein four-group: xor addition, every element its own inverse", () => {
  for (const a of T.COLORS) {
    assert.equal(T.add(a, T.C0), a);                      // zero_add / add_zero
    assert.equal(T.add(a, a), T.C0);                      // Color.add_self
    for (const b of T.COLORS) {
      assert.equal(T.add(a, b), T.add(b, a));              // add_comm
      assert.equal(T.add(a, b) === T.C0, a === b);         // Color.add_eq_zero_iff
      for (const c of T.COLORS) assert.equal(T.add(T.add(a, b), c), T.add(a, T.add(b, c)));
      // Color.hi_add / Color.lo_add: the bits xor independently
      assert.equal(T.hi(T.add(a, b)), T.hi(a) !== T.hi(b));
      assert.equal(T.lo(T.add(a, b)), T.lo(a) !== T.lo(b));
      assert.equal(T.ofBits(T.hi(a), T.lo(a)), a);         // bitsEquiv
    }
  }
  // the specific table of Color.add
  assert.equal(T.add(T.C1, T.C2), T.C3);
  assert.equal(T.add(T.C1, T.C3), T.C2);
  assert.equal(T.add(T.C2, T.C3), T.C1);
});

t("EdgePerm permutes the three nonzero colours and fixes c0; rotTo lands on c1", () => {
  const gs = Object.values(T.EDGE_PERMS);
  assert.equal(gs.length, 6);
  for (const g of gs) {
    assert.equal(g[T.C0], T.C0);                                   // every eIJK fixes c0
    eq([...g.slice(1)].sort(), [1, 2, 3]);                         // a permutation of the rest
    // the action is additive: g (c + d) = g c + g d (EdgePerm acts by AddEquiv)
    for (const a of T.COLORS) for (const b of T.COLORS) assert.equal(g[T.add(a, b)], T.add(g[a], g[b]));
  }
  // eIJK sends c1 ↦ cI, c2 ↦ cJ, c3 ↦ cK
  eq(T.EDGE_PERMS.e312, [0, 3, 1, 2]);
  for (const c of T.NONZERO) assert.equal(T.rotTo(c)[c], T.C1);    // rotTo_apply_self
});

t("trace / untrace are inverse, and a trace always sums to zero", () => {
  for (const n2 of [2, 3, 4, 5, 6]) for (const rc of T.ringColorings(n2)) {
    const et = T.trace(rc);
    assert.equal(et.length, n2);
    assert.equal(T.sum(et), T.C0, "a complete trace sums to 0");
    eq(T.untrace(rc[0], et), rc, "untrace c₀ (trace l) = l");
    // partialTrace is the first n-1 entries, completeTrace puts back the last
    eq(T.completeTrace(T.partialTrace(rc)), et);
    assert.equal(T.partialTrace(rc).length, n2 - 1);
    // a proper ring colouring has a zero-free trace, and conversely
    assert.ok(et.every((c) => c !== T.C0));
    for (let i = 0; i < n2; i++) assert.equal(et[i], T.add(rc[i], rc[(i + 1) % n2]));
  }
  // ring traces are exactly the zero-free lists summing to 0
  for (const n2 of [2, 3, 4, 5, 6, 7]) {
    const rt = T.ringTraces(n2);
    assert.equal(rt.length, T.ringTraceCount(n2), `|ring traces| for n=${n2}`);
    const fromColorings = new Set(T.ringColorings(n2).map((rc) => T.trace(rc).join("")));
    assert.equal(fromColorings.size, rt.length, "every zero-free zero-sum list is a trace");
  }
});

t("normTail / evenTrace / evenNormTail follow Color.lean", () => {
  eq(T.normTail([]), [T.C0]);
  eq(T.normTail([T.C0, T.C1]), [T.C0], "an improper trace goes to the failure value");
  for (const et of T.ringTraces(4)) {
    const nt = T.normTail(et);
    assert.equal(nt.length, 3);
    // rotate so the head becomes c1, then drop it
    eq(nt, et.slice(1).map((c) => T.rotTo(et[0])[c]));
    assert.equal(T.evenTrace(et), T.evenTail(nt));
    // evenPerm is the identity on even traces and the (c2 c3) swap otherwise
    eq(T.evenNormTail(et), nt.map((c) => (T.evenTrace(et) ? c : T.EDGE_PERMS.e132[c])));
    assert.ok(T.evenTail(T.evenNormTail(et)), "the canonical form is even");
  }
  assert.equal(T.evenTail([T.C1, T.C2, T.C3]), true);   // c2 comes first
  assert.equal(T.evenTail([T.C1, T.C3, T.C2]), false);  // c3 comes first
  assert.equal(T.evenTail([T.C1, T.C1]), true);         // neither occurs
});

// ================================================================ Bulk: the index
t("the base-3 trace index round-trips, and only some indices are ring traces", () => {
  // digitOfColour / colourOfDigit (Bulk/Flip.lean, Bulk/Digits.lean)
  for (const d of [0, 1, 2]) assert.equal(T.digitOfColour(T.colourOfDigit(d)), d);
  for (const c of T.NONZERO) assert.equal(T.colourOfDigit(T.digitOfColour(c)), c);
  assert.equal(T.digitOfColour(T.C0), 0, "a c0 digit reads as 0 (the getD default)");
  for (const n2 of [2, 3, 4, 5, 6]) {
    const m = n2 - 1;
    // indexOf ∘ traceOf = id on the whole index space (Bulk/Index.lean digit_idxAux)
    for (let i = 0; i < T.indexSpace(n2); i++) {
      const et = T.traceOf(m, i);
      assert.equal(et.length, n2);
      assert.equal(T.indexOf(m, et), i, `traceOf/indexOf at n=${n2} i=${i}`);
      for (let p = 0; p < m; p++) assert.equal(T.digit(p, i), T.digitOfColour(et[p]));
      assert.ok(i < 3 ** m, "idxAux_lt");
    }
    // traceOf ∘ indexOf = id on real ring traces, and they are the indices with a
    // nonzero closing colour
    const real = T.ringTraces(n2);
    for (const et of real) eq(T.traceOf(m, T.indexOf(m, et)), et);
    assert.equal(T.popCount(T.ringTraceMask(n2)), real.length);
    for (let i = 0; i < T.indexSpace(n2); i++)
      assert.equal(T.isRingTraceIndex(n2, i), T.sum(T.traceOf(m, i).slice(0, m)) !== T.C0);
  }
  // a set of traces is one number with 3^(n-1) bits
  const mask = T.maskOf([0, 4, 7]);
  eq(T.maskBits(mask, 9), [0, 4, 7]);
  assert.equal(T.popCount(mask), 3);
});

// ================================================================ Hypermap.lean
const HYPERMAPS = Object.keys(HM.PRESETS);
t("every hypermap preset satisfies node * face * edge = 1, and two of three force the third", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name);
    assert.ok(HM.relationHolds(H), `${name}: node (face (edge x)) = x`);
    for (const p of [H.edge, H.node, H.face]) assert.ok(HM.isPerm(p));
    // mk from any two gives the same hypermap
    eq(HM.mk({ edge: H.edge, face: H.face }).node, H.node, `${name}: node is forced`);
    eq(HM.mk({ node: H.node, face: H.face }).edge, H.edge, `${name}: edge is forced`);
    eq(HM.mk({ edge: H.edge, node: H.node }).face, H.face, `${name}: face is forced`);
    // the three rotations of the identity (face_edge_node, edge_node_face)
    for (const x of H.darts) {
      assert.equal(H.face[H.edge[H.node[x]]], x);   // nodeK
      assert.equal(H.edge[H.node[H.face[x]]], x);   // faceK
    }
  }
});

t("genus: planar presets are 0, the torus is 1, and the Euler difference is always even", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name);
    const diff = HM.eulerLhs(H) - HM.eulerRhs(H);
    assert.ok(diff >= 0 && diff % 2 === 0, `${name}: evenGenus — lhs - rhs = ${diff}`);
    assert.equal(HM.genus(H), diff / 2);
    assert.equal(HM.planar(H), HM.genus(H) === 0);
    // EulerLhs = 2 * compCount + #darts, EulerRhs = the three orbit counts
    assert.equal(HM.eulerLhs(H), 2 * HM.compCount(H) + H.n);
    assert.equal(HM.eulerRhs(H), HM.cycleCount(H.edge) + HM.cycleCount(H.node) + HM.cycleCount(H.face));
  }
  for (const name of ["triangle", "square-2faces", "tetrahedron", "cube", "custom"])
    assert.equal(HM.genus(HM.preset(name)), 0, `${name} is planar`);
  assert.equal(HM.genus(HM.preset("torus")), 1, "the torus preset has genus 1");
  assert.equal(HM.planar(HM.preset("torus")), false);
  // for a connected plain map, genus 0 is V - E + F = 2
  for (const name of ["triangle", "square-2faces", "tetrahedron", "cube"]) {
    const H = HM.preset(name);
    const V = HM.cycleCount(H.node), E = HM.cycleCount(H.edge), F = HM.cycleCount(H.face);
    assert.equal(V - E + F, 2, `${name}: V - E + F`);
  }
  const Tor = HM.preset("torus");
  assert.equal(HM.cycleCount(Tor.node) - HM.cycleCount(Tor.edge) + HM.cycleCount(Tor.face), 0, "torus: V - E + F = 2 - 2g = 0");
});

t("Plain, Cubic and the special Euler formula of Geometry.lean", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name);
    assert.ok(HM.plain(H), `${name}: every preset here is Plain`);
    // Plain.card_eq: #darts = 2 * #edges
    assert.equal(H.n, 2 * HM.cycleCount(H.edge));
    if (HM.cubic(H)) assert.equal(H.n, 3 * HM.cycleCount(H.node));  // Cubic.card_eq
    if (HM.plain(H) && HM.cubic(H) && HM.connected(H))              // cubic_Euler
      assert.equal(HM.planar(H), 6 * HM.cycleCount(H.face) === H.n + 12, `${name}: cubic_Euler`);
  }
  assert.ok(HM.cubic(HM.preset("tetrahedron")));
  assert.ok(HM.cubic(HM.preset("cube")));
  assert.ok(!HM.cubic(HM.preset("triangle")), "a triangle's nodes have two darts, not three");
  // arity is the size of the face orbit
  const Tet = HM.preset("tetrahedron");
  for (const x of Tet.darts) assert.equal(HM.arity(Tet, x), 3);
  assert.ok(!HM.pentagonal(Tet));
});

t("Coloring: constant on faces, different across every edge; and a bridge blocks it", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name);
    for (const fc of HM.coloringsOfFaces(H, 4, 40)) {
      const k = HM.dartColors(H, fc);
      assert.ok(HM.isColoring(H, k), `${name}: the search really returns a Coloring`);
    }
    // FourColorable.bridgeless: a colourable map has no face containing both ends of an E-link
    if (HM.fourColorable(H)) assert.ok(HM.bridgeless(H), `${name}: colourable ⟹ bridgeless`);
  }
  assert.equal(HM.chromaticFaces(HM.preset("tetrahedron")), 4, "K4's four faces are pairwise adjacent");
  assert.equal(HM.chromaticFaces(HM.preset("cube")), 3);
  assert.equal(HM.chromaticFaces(HM.preset("triangle")), 2);
  assert.equal(HM.fourColorable(HM.preset("torus")), false, "the torus preset has a loop, so no Coloring at all");
  assert.equal(HM.bridgeless(HM.preset("torus")), false);
});

t("dual swaps node and face and keeps the genus; GraphColoring is Coloring of the dual", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name), D = HM.dual(H);
    assert.ok(HM.relationHolds(D), `${name}: the dual is a hypermap`);
    assert.equal(HM.genus(D), HM.genus(H), "genus_dual");
    assert.equal(HM.cycleCount(D.node), HM.cycleCount(H.face));
    assert.equal(HM.cycleCount(D.face), HM.cycleCount(H.node));
    const fc = HM.coloringsOfFaces(D, 4, 1)[0];
    if (fc) assert.ok(HM.isGraphColoring(H, HM.dartColors(D, fc)), "coloring_dual_iff");
  }
});

t("cycle notation round-trips, and fromFaces agrees with Euler on every polyhedron", () => {
  for (const name of HYPERMAPS) {
    const H = HM.preset(name);
    const back = HM.permFromCycles(H.n, HM.parseCycles(HM.showCycles(H.edge), H.n));
    eq(back, H.edge, `${name}: showCycles/parseCycles`);
  }
  assert.throws(() => HM.parseCycles("(0 1)(1 2)", 3), /occurs twice/);
  assert.throws(() => HM.parseCycles("(0 9)", 3), /not in/);
  for (const [name, faces] of Object.entries(L.POLYHEDRA)) {
    assert.equal(L.checkFaces(faces), null, `${name}: every directed edge occurs once`);
    const H = HM.fromFaces(faces), g = L.graphOfFaces(faces);
    assert.ok(HM.relationHolds(H));
    assert.equal(HM.cycleCount(H.face), faces.length, `${name}: face orbits are the faces`);
    assert.equal(HM.cycleCount(H.node), g.n, `${name}: node orbits are the vertices`);
    assert.equal(HM.cycleCount(H.edge), g.edges.length);
    assert.equal(HM.genus(H), 0, `${name}: a polyhedron is planar`);
  }
});

// ================================================================ RealPlane.lean, grids
t("a shared corner is not Adjacent: the checkerboard needs only two colours", () => {
  const g = PM.presetGrid("checkerboard");
  eq(PM.regionsOf(g), ["A", "B", "C", "D"]);
  assert.ok(PM.adjacent(g, "A", "B"));
  assert.ok(PM.adjacent(g, "A", "C"));
  assert.ok(!PM.adjacent(g, "A", "D"), "the diagonal pair meets only at the centre point, where all four regions close in");
  assert.ok(!PM.adjacent(g, "B", "C"));
  eq(PM.cornerOnlyPairs(g).map((p) => p.join("")).sort(), ["AD", "BC"]);
  assert.equal(PM.chromatic(g), 2);
  // the centre is in the closure of all four regions, so it is not in notCorner
  const cs = PM.corners(g);
  assert.equal(cs.length, 1);
  eq(cs[0].regions, ["A", "B", "C", "D"]);
});

// `notCorner m = {z | AtMostRegions 2 (cornerMap m z)}` (RealPlane.lean:159) counts *regions*,
// not geometric corners: a lattice point where only two regions close in IS in `notCorner`, so
// two cells meeting corner to corner with nothing else around them are `Adjacent`.
t("Adjacent is about notCorner, not about sharing a segment", () => {
  // two single cells meeting only at one lattice point, nothing else covered
  const diag = { w: 2, h: 2, cells: ["A", null, null, "B"] };
  assert.equal(PM.sharedEdges(diag, "A", "B"), 0, "they share no border segment");
  assert.ok(PM.touchAtNotCorner(diag, "A", "B"), "the shared point is in the closure of just two regions");
  assert.ok(PM.adjacent(diag, "A", "B"), "so the Lean's Adjacent holds");
  eq(PM.corners(diag), [], "no point lies in three or more closures");
  eq(PM.cornerOnlyPairs(diag), [], "and no pair is corner-only");
  assert.equal(PM.chromatic(diag), 2);
  // add a third region at that same point and it stops being a notCorner point
  const three = { w: 2, h: 2, cells: ["A", "C", null, "B"] };
  assert.ok(!PM.touchAtNotCorner(three, "A", "B"), "three regions close on the only point A and B share");
  assert.ok(!PM.adjacent(three, "A", "B"));
  assert.ok(PM.adjacent(three, "A", "C"), "A and C still share a segment");
  eq(PM.cornerOnlyPairs(three).map((q) => q.join("")), ["AB"]);
});

t("the Nonvacuity map: four pairwise adjacent regions, so three colours fail", () => {
  const g = PM.presetGrid("nonvacuity");
  const rs = PM.regionsOf(g);
  eq(rs, ["A", "B", "C", "D"]);
  for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++)
    assert.ok(PM.adjacent(g, rs[i], rs[j]), `${rs[i]}${rs[j]} must be adjacent`);
  assert.equal(PM.colorSearch(g, 3), null, "three colours cannot do it");
  assert.ok(PM.colorSearch(g, 4), "four can");
  assert.equal(PM.chromatic(g), 4, "the constant 4 is tight");
  for (const r of rs) assert.ok(PM.regionConnected(g, r), "each region is connected");
});

t("the other grid presets behave as their notes say", () => {
  assert.equal(PM.chromatic(PM.presetGrid("wheel5")), 4, "an odd ring plus a hub needs four");
  const ring = PM.presetGrid("ring");
  assert.equal(PM.chromatic(ring), 2);
  assert.ok(!PM.adjacent(ring, "A", "D"), "regions across the uncovered middle are not adjacent");
  const isl = PM.presetGrid("islands");
  assert.ok(!PM.regionConnected(isl, "E"), "E is in two pieces, so IsConnectedRegion fails");
  for (const r of PM.regionsOf(isl)) if (r !== "E") assert.ok(PM.regionConnected(isl, r));
  assert.equal(PM.chromatic(isl), 5, "with a disconnected region, four colours are not enough");
  assert.equal(PM.regionsOf(PM.presetGrid("blank")).length, 0);
  // every colouring the search returns is proper
  for (const name of Object.keys(PM.GRID_PRESETS)) {
    const g = PM.presetGrid(name);
    const k = PM.chromatic(g);
    if (k) assert.ok(PM.colorValid(g, PM.colorSearch(g, k)), `${name}: search gives a proper colouring`);
  }
  // setAt is pure
  const g0 = PM.presetGrid("checkerboard");
  const g1 = PM.setAt(g0, 0, 0, "Z");
  assert.equal(PM.at(g0, 0, 0), "A");
  assert.equal(PM.at(g1, 0, 0), "Z");
});

// ============================================== RealPlane.lean, cell-complex regions
t("IsOpenRegion, regionClosure and IsConnectedRegion on the region presets", () => {
  const open1 = PM.presetRegions("open-square");
  assert.ok(PM.isOpenCells(open1.K, open1.regions[0].cells));
  assert.ok(PM.isConnectedCells(open1.K, open1.regions[0].cells));
  const closed = PM.presetRegions("closed-square");
  const w = PM.openWitness(closed.K, closed.regions[0].cells);
  assert.ok(w, "a closed square is not open");
  assert.ok(w.cell.dim < 2, "the witness is a boundary point of the region");
  assert.ok(!closed.regions[0].cells.some((c) => closed.K.key(c) === closed.K.key(w.outside)));
  const half = PM.presetRegions("half-open-square");
  assert.ok(!PM.isOpenCells(half.K, half.regions[0].cells), "one closed edge already fails IsOpenRegion");
  const punc = PM.presetRegions("punctured-square");
  assert.ok(PM.isOpenCells(punc.K, punc.regions[0].cells), "removing a point keeps a region open");
  assert.ok(PM.isConnectedCells(punc.K, punc.regions[0].cells), "and connected");
  const two = PM.presetRegions("two-squares");
  assert.ok(PM.isOpenCells(two.K, two.regions[0].cells));
  assert.equal(PM.cellComponents(two.K, two.regions[0].cells).length, 2, "two pieces");
  assert.ok(!PM.isConnectedCells(two.K, two.regions[0].cells));
  // the closure only ever grows the region
  for (const name of Object.keys(PM.REGION_PRESETS)) {
    const { K, regions } = PM.presetRegions(name);
    for (const r of regions) {
      const cl = PM.closureCells(K, r.cells);
      assert.ok(cl.length >= r.cells.length);
      const keys = new Set(cl.map(K.key));
      for (const c of r.cells) assert.ok(keys.has(K.key(c)), "a region is inside its closure");
      eq(PM.closureCells(K, cl).map(K.key).sort(), cl.map(K.key).sort(), "closure is idempotent");
    }
  }
});

t("border and notCorner: the origin of four-quadrants is a corner, an axis point is not", () => {
  const tsq = PM.presetRegions("touching-squares");
  const b = PM.borderCells(tsq.K, tsq.regions[0].cells, tsq.regions[1].cells);
  assert.equal(b.length, 3, "the border is the segment x = 1, 0 ≤ y ≤ 1: three cells");
  assert.ok(b.every((c) => c.x === 1));
  assert.equal(b.filter((c) => c.dim === 1).length, 1, "one of them is the open segment");
  const q = PM.presetRegions("four-quadrants");
  const cells = q.regions.map((r) => r.cells);
  const origin = q.K.cells.find((c) => c.x === 0 && c.y === 0);
  assert.equal(PM.closureCount(q.K, cells, origin), 4, "cornerMap keeps four regions at the origin");
  const axis = q.K.cells.find((c) => c.x === 0 && c.y === 0.5);
  assert.equal(PM.closureCount(q.K, cells, axis), 2, "on the axis only two remain, so it is in notCorner");
  const inside = q.K.cells.find((c) => c.x === 0.5 && c.y === 0.5);
  assert.equal(PM.closureCount(q.K, cells, inside), 1);
});

// ================================================================ Tait and Kempe
t("Tait: the sums of adjacent face colours are a proper 3-edge-colouring", () => {
  for (const name of Object.keys(KP.PRESETS)) {
    const M = KP.preset(name);
    assert.ok(KP.isCubic(M), `${name} is cubic`);
    const all = KP.faceColorings(M, 4);
    assert.ok(all.length > 0);
    for (const fc of all.slice(0, 40)) {
      assert.ok(KP.isProperFaceColoring(M, fc));
      const ec = KP.taitEdgeColors(M, fc);
      assert.equal(KP.edgeColoringProblem(M, ec), null, `${name}: proper 3-edge-colouring`);
      assert.ok(ec.every((c) => c !== T.C0), "no edge gets c0, because adjacent faces differ");
      assert.ok(KP.nodeSums(M, ec).every((s) => s === T.C0), "the three colours at a node sum to c0");
      // and the correspondence inverts, up to adding a constant colour
      const fc2 = KP.facesFromEdges(M, ec);
      assert.ok(fc2, "the edge colouring comes from a face colouring");
      const shift = T.add(fc[0], fc2[0]);
      eq(fc2.map((c) => T.add(c, shift)), fc, "faces → edges → faces, up to a translation");
    }
  }
});

t("a Kempe swap keeps the colouring proper, and the chains are disjoint cycles", () => {
  for (const name of Object.keys(KP.PRESETS)) {
    const M = KP.preset(name);
    const fcs = KP.faceColorings(M, 4, 12);
    for (const fc of fcs) {
      const ec = KP.taitEdgeColors(M, fc);
      for (const [a, b] of [[1, 2], [1, 3], [2, 3]]) {
        const chains = KP.edgeChains(M, ec, a, b);
        const flat = chains.flat();
        assert.equal(new Set(flat).size, flat.length, "the chains are disjoint");
        eq(flat.slice().sort((x, y) => x - y), M.edges.filter((e) => ec[e.i] === a || ec[e.i] === b).map((e) => e.i),
          "together they are every edge of those two colours");
        for (const ch of chains) {
          // in a cubic map each chain is a cycle: every vertex it meets meets it twice
          const deg = new Map();
          for (const i of ch) { const e = M.edges[i]; for (const v of [e.u, e.v]) deg.set(v, (deg.get(v) || 0) + 1); }
          assert.ok([...deg.values()].every((d) => d === 2), `${name}: a chain is a cycle`);
          const ec2 = KP.swapChain(ec, ch, a, b);
          assert.equal(KP.edgeColoringProblem(M, ec2), null, "a swap keeps the edge colouring proper");
          const fc2 = KP.facesFromEdges(M, ec2);
          assert.ok(fc2 && KP.isProperFaceColoring(M, fc2), "and still comes from a proper face colouring");
        }
        // face chains: swapping a two-colour component keeps the face colouring proper
        for (const ch of KP.faceChains(M, fc, a, b))
          assert.ok(KP.isProperFaceColoring(M, KP.swapFaceChain(fc, ch, a, b)), "face Kempe swap");
      }
    }
  }
});

// ================================================================ Chromogram.lean
t("matchStep and matchg follow Chromogram.lean's table", () => {
  eq(RD.matchStep(T.C1, RD.SKIP, []), [], "c1 matches skip");
  assert.equal(RD.matchStep(T.C1, RD.PUSH, []), null);
  eq(RD.matchStep(T.C2, RD.PUSH, []), [false], "c2 pushes parity false");
  eq(RD.matchStep(T.C3, RD.PUSH, []), [true]);
  eq(RD.matchStep(T.C2, RD.POP0, [false]), [], "pop0 closes a chord of the same colour");
  assert.equal(RD.matchStep(T.C2, RD.POP0, [true]), null);
  eq(RD.matchStep(T.C2, RD.POP1, [true]), []);
  eq(RD.matchStep(T.C3, RD.POP0, [true]), []);
  eq(RD.matchStep(T.C3, RD.POP1, [false]), []);
  assert.equal(RD.matchStep(T.C0, RD.SKIP, []), null, "c0 matches nothing");
  // matchg needs the chord stack empty at the end; matchpg does not
  assert.equal(RD.matchg([], [T.C2], [RD.PUSH]), false);
  assert.equal(RD.matchpg([], [T.C2], [RD.PUSH]), true);
  assert.equal(RD.matchg([], [T.C2, T.C2], [RD.PUSH, RD.POP0]), true);
  assert.equal(RD.matchg([], [T.C2, T.C3], [RD.PUSH, RD.POP0]), false);
  assert.equal(RD.matchg([], [T.C2, T.C3], [RD.PUSH, RD.POP1]), true);
  // balanced also pins the parity, which is why a balanced chromogram's traces sum to 0
  assert.equal(RD.balanced(0, false, [RD.SKIP]), false);
  assert.equal(RD.balanced(0, false, [RD.SKIP, RD.SKIP]), true);
  assert.equal(RD.balanced(0, false, [RD.PUSH, RD.POP0]), true);
  assert.equal(RD.balanced(0, false, [RD.POP0]), false);
  // chromogramsOf lists exactly the chromograms a trace matches
  for (const n2 of [3, 4]) for (const et of RD.universe(n2)) {
    const gs = RD.chromogramsOf(et);
    for (const w of gs) assert.ok(RD.matchg([], et, w));
    // brute force over all 4^n words agrees
    let count = 0;
    const words = (k) => (k === 0 ? [[]] : words(k - 1).flatMap((w) => RD.GRAM_SYMBOLS.map((s) => [...w, s])));
    for (const w of words(n2)) if (RD.matchg([], et, w)) count++;
    assert.equal(gs.length, count, `chromogramsOf ${et}`);
  }
});

t("the Kempe closure loop returns a genuinely Kempe-closed set, disjoint from the good traces", () => {
  for (const name of Object.keys(RD.PRESETS)) {
    const C = RD.preset(name);
    const res = RD.dReducible(C);
    const { universe: U, inTree, index } = res.coclosure;
    const good = new Set(res.good.map((et) => et.join("")));
    // disjoint from the good traces
    U.forEach((et, i) => { if (inTree[i]) assert.ok(!good.has(et.join("")), `${name}: the tree avoids the good traces`); });
    // and Kempe-closed: closed under colour permutations, and each member answers some
    // chromogram entirely inside the set (KempeClosed of Chromogram.lean)
    U.forEach((et, i) => {
      if (!inTree[i]) return;
      for (const g of Object.values(T.EDGE_PERMS))
        assert.ok(inTree[index.get(T.mapPerm(g, et).join(""))], `${name}: closed under EdgePerm`);
      const ok = RD.chromogramsOf(et).some((w) => U.every((et2, j) => !RD.matchg([], et2, w) || inTree[j]));
      assert.ok(ok, `${name}: ${et} answers some chromogram inside the set`);
    });
    // the co-closure is exactly the complement
    U.forEach((_, i) => assert.equal(res.coclosure.inCoclosure[i], !inTree[i]));
  }
});

t("D-reducibility: the Birkhoff diamond is reducible, a lone pentagon is not", () => {
  const bd = RD.dReducible(RD.preset("birkhoff-diamond"));
  assert.equal(bd.nTraces, T.ringTraceCount(6));
  assert.equal(bd.nTraces, 183);
  assert.ok(bd.nGood > 0 && bd.nGood < bd.nTraces, "some ring colourings do not extend directly");
  assert.equal(bd.reducible, true, "the Birkhoff diamond is D-reducible");
  assert.equal(bd.treeSize, 0, "nothing survives the closure loop");
  const tr = RD.dReducible(RD.preset("triangle-ring"));
  assert.equal(tr.reducible, true, "a country with four neighbours is reducible");
  assert.equal(tr.nTraces, T.ringTraceCount(4));
  assert.ok(tr.nGood < tr.nTraces, "the ring colourings that use all four colours do not extend directly");
  assert.equal(tr.treeSize, 0, "but the closure loop removes everything, so they are all in the co-closure");
  const pent = RD.dReducible(RD.preset("nonreducible-toy"));
  assert.equal(pent.reducible, false, "a lone pentagon is not reducible — Kempe's gap");
  assert.ok(pent.stuck.length > 0);
  // the traces that extend are exactly the ones with a witness, and the witness is proper
  for (const name of Object.keys(RD.PRESETS)) {
    const C = RD.preset(name);
    for (const r of RD.traceReport(C)) {
      eq(T.trace(r.colorings[0]), r.trace);
      assert.equal(!!r.witness, r.extendable);
      if (!r.witness) continue;
      const { rc, inner } = r.witness;
      C.ringEdges.forEach((ps, k) => ps.forEach((p) => assert.notEqual(inner[k], rc[p], `${name}: interior differs from the ring`)));
      C.innerEdges.forEach(([a, b]) => assert.notEqual(inner[a], inner[b]));
    }
  }
});

// ================================================================ Discharge.lean
t("the total charge of a triangulation of the sphere is 12, by Euler", () => {
  for (const name of ["icosahedron", "pentakis"]) {
    const Tri = DC.preset(name);
    assert.ok(DC.isTriangulation(Tri), `${name} is a triangulation`);
    assert.equal(DC.totalCharge(Tri), 12, `${name}: Σ (6 - deg v) = 12`);
    assert.equal(DC.eulerCharge(Tri), 12, "and 6V - 2E = 12");
    assert.equal(Tri.edges.length, 3 * Tri.n - 6, "E = 3V - 6 for a triangulation");
    assert.ok(Tri.charge.some((c) => c > 0), "so some vertex is positively charged");
  }
  eq(DC.preset("icosahedron").degree, new Array(12).fill(5));
  const pk = DC.preset("pentakis").degree;
  assert.equal(pk.filter((d) => d === 5).length, 12);
  assert.equal(pk.filter((d) => d === 6).length, 20);
  // a random triangulation, however grown, still totals 12 — and discharging conserves it
  let rnd = 1;
  const next = () => { rnd = (rnd * 48271) % 2147483647; return rnd / 2147483647; };
  for (let i = 0; i < 25; i++) {
    const Tri = DC.randomTriangulation(undefined, 1 + (i % 6), next);
    assert.ok(DC.isTriangulation(Tri));
    assert.equal(DC.totalCharge(Tri), 12);
    const d = DC.discharge(Tri, "simple");
    assert.equal(d.fifths.reduce((a, b) => a + b, 0), 60, "the rule moves charge, it does not create it");
    assert.ok(d.positive.length > 0, "and some vertex stays positive");
    const none = DC.discharge(Tri, "none");
    assert.equal(none.moves.length, 0);
    eq(none.fifths, Tri.charge.map((c) => 5 * c));
    // every move goes from a degree-5 vertex to a neighbour of degree ≥ 7
    for (const [v, w] of d.moves) {
      assert.equal(Tri.degree[v], 5);
      assert.ok(Tri.degree[w] >= 7);
      assert.ok(Tri.nbrs[v].includes(w));
    }
  }
});

// ================================================================ Finitize.lean
t("the grid-point enumeration is injective on indices and hits the scaled grid points", () => {
  const seen = new Set();
  for (let i = 0; i < 400; i++) {
    const k = JSON.stringify(CP.stdIndex(i));
    assert.ok(!seen.has(k), `stdIndex repeats at ${i}`);
    seen.add(k);
  }
  for (const want of [{ s: 0, a: 0, b: 0 }, { s: 0, a: 1, b: 0 }, { s: 1, a: -1, b: 2 }, { s: 2, a: 0, b: 1 }])
    assert.ok([...Array(400).keys()].some((i) => JSON.stringify(CP.stdIndex(i)) === JSON.stringify(want)),
      `exists_stdPoint: ${JSON.stringify(want)} must occur`);
  for (let i = 0; i < 50; i++) {
    const { s, a, b } = CP.stdIndex(i);
    eq(CP.stdPoint(i), [a / 2 ** s, b / 2 ** s], "stdPoint is scalePoint of the grid point");
  }
});

t("pmap grows with n, keeps its regions, and the pigeonhole limit is a real colouring", () => {
  for (const name of ["nonvacuity", "checkerboard", "wheel5", "ring", "islands"]) {
    const g = PM.presetGrid(name);
    const place = ([x, y]) => [x + g.w / 2, y + g.h / 2];
    const ns = CP.interestingLevels(g, 800, place);
    const ch = CP.chain(g, ns, 4, place);
    const regions = PM.regionsOf(g);
    // inPmap is monotone (inPmap_mono) and eventually everything
    for (let i = 1; i < ch.length; i++)
      for (const r of ch[i - 1].regions) assert.ok(ch[i].regions.includes(r), `${name}: inPmap_mono`);
    eq(ch[ch.length - 1].regions.slice().sort(), regions, `${name}: every region is met in the end`);
    for (const l of ch) {
      // pmap_apply: the surviving regions are unchanged
      for (const r of l.regions) eq(PM.cellsOf(l.sub, r), PM.cellsOf(g, r));
      if (l.col) assert.ok(PM.colorValid(l.sub, l.col), `${name}: each level's colouring is proper`);
    }
    const lim = CP.pigeonholeLimit(ch, regions);
    if (PM.chromatic(g) <= 4) {
      assert.ok(lim.limit, `${name}: a limit exists`);
      assert.ok(lim.levels.length > 0);
      assert.ok(CP.limitValid(g, lim.limit), `${name}: the limit colours the whole map`);
      for (const l of lim.levels) for (const r of regions) assert.equal(l.col[r], lim.limit[r], "the chosen levels all agree");
    } else {
      assert.equal(lim.limit, null, `${name}: nothing to take a limit of when four colours do not suffice`);
    }
  }
});

// ================================================================ layout, dom, registry
t("stellate turns a polyhedron into a triangulation and keeps the Euler count", () => {
  for (const [name, faces] of Object.entries(L.POLYHEDRA)) {
    if (name === "triangle" || name === "square-2faces") continue;
    const st = L.stellate(faces);
    assert.equal(L.checkFaces(st), null, `stellate ${name}`);
    assert.ok(st.every((f) => f.length === 3));
    const g = L.graphOfFaces(st);
    assert.equal(g.n - g.edges.length + st.length, 2, `stellate ${name}: V - E + F = 2`);
  }
  assert.match(L.checkFaces([[0, 1, 2]]), /missing/, "a single face is not an embedding");
  assert.match(L.checkFaces([[0, 1, 2], [0, 1, 2]]), /twice/);
  // the drawing is finite and inside the box
  for (const faces of Object.values(L.POLYHEDRA)) {
    const g = L.graphOfFaces(faces);
    const pos = L.fitBox(L.tutte(g.nbrs, L.biggestFace(faces), { iters: 120 }), 300);
    assert.ok(pos.every(([x, y]) => Number.isFinite(x) && Number.isFinite(y) && x >= 0 && x <= 300 && y >= 0 && y <= 300));
  }
});

// Several widgets re-render themselves from the stepper's callback, so the stepper must not
// fire it while being constructed — that recursed forever in an earlier revision.
t("stepper clamps, and does not fire onset on construction", () => {
  const mk = () => ({ children: [], className: "", textContent: "", nodeType: 1,
    setAttribute() {}, addEventListener() {}, append(...k) { this.children.push(...k); } });
  globalThis.document = { createElement: mk, createTextNode: (s) => ({ nodeType: 3, textContent: String(s) }) };
  assert.equal(clampStep(-3, 5), 0);
  assert.equal(clampStep(9, 5), 5);
  const calls = [];
  const st = stepper(3, (i) => calls.push(i), 7);
  eq(calls, [], "onset must not fire during construction");
  assert.equal(st.index, 3, "i0 is clamped to total");
  st.go(1); st.go(-5); st.go(99);
  eq(calls, [1, 0, 3]);
  delete globalThis.document;
});

t("every widget type the schema allows is implemented, and no extras", () => {
  const schema = JSON.parse(fs.readFileSync(path.join(SITE, "schema/node.schema.json"), "utf8"));
  const allowed = schema.properties.widgets.items.properties.type.enum;
  eq(WIDGET_TYPES.slice().sort(), allowed.slice().sort(), "widgets.js registry = the schema enum");
});

console.log(`widget logic: all ${n} test groups passed`);
