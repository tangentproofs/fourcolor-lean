---
id: Hypermap
title: "Hypermap: three permutations of darts"
summary: "A hypermap on a type `D` of *darts* is three permutations `edge`, `node`, `face` of `D` satisfying the single group equation `node * face * edge = 1`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The field names `edge`, `node`, `face` carry no geometric meaning at the point of definition. Upstream's own docstring says so: *Despite the names, this file develops only notions symmetric in the three permutations; their geometric reading is fixed later, in the colouring theory.* The asymmetry arrives with [Hypermap.Coloring](#/node/Hypermap.FourColorable), which makes the colour constant on faces and different across edges."
  - "`Equiv.Perm D` is a bijection `D ≃ D`, and `node * face * edge` is composition in Mathlib's `Perm` group. Mathlib's convention is that `(f * g) x = f (g x)`, so `node * face * edge = 1` says `node (face (edge x)) = x` for every `x` — this is the lemma `edgeK`. The docstring's phrase *the composite `node ∘ face ∘ edge`* matches that reading."
  - "`D` is an arbitrary `Type*` here: a hypermap need not be finite. Finiteness is a separate `[Finite D]` instance, demanded by most of the theory (orbit counts, genus, Euler's formula) and by everything in the four-colour proof."
  - "A hypermap is not a graph. The three permutations are a *combinatorial encoding of an embedded* graph: the orbits of `edge` are its edges, the orbits of `node` its vertices, the orbits of `face` its faces. Which of them you call what is a convention; `dual` and `mirror` permute the roles."
widgets:
  - type: hypermap
    title: "A triangle on the sphere: three cycles, one identity"
    config:
      preset: triangle
      show: [cycles, relation]
  - type: hypermap
    title: "K4 as a hypermap: plain and cubic"
    config:
      preset: tetrahedron
      show: [cycles, relation, plain, cubic]
quiz:
  - q: "How many fields does `structure Hypermap D` have?"
    type: number
    answer: 4
    explain: "Three permutations — `edge`, `node`, `face` : `Perm D` — plus the proof field `node_face_edge : node * face * edge = 1`. Hypermap.lean, lines 121-133."
  - q: "Which product is required to be the identity?"
    type: choice
    choices:
      - "`edge * node * face = 1`"
      - "`node * face * edge = 1`"
      - "`edge * face * node = 1`"
      - "all three of the above are fields of the structure"
    answer: 1
    explain: "The field is `node_face_edge : node * face * edge = 1`. The other two rotations, `face * edge * node = 1` and `edge * node * face = 1`, are *theorems* (`face_edge_node`, `edge_node_face`), proved from it by `mul_rotate_eq_one`. Each gives a cancellation lemma: `edgeK`, `nodeK`, `faceK`."
  - q: "In a hypermap, `node (face (edge x))` equals what, for every dart `x`?"
    type: choice
    choices: ["`edge x`", "`x`", "`face x`", "nothing in general"]
    answer: 1
    explain: "`@[simp] theorem edgeK (x : D) : G.node (G.face (G.edge x)) = x`, obtained by applying the field `node_face_edge` at `x`."
  - q: "`Hypermap.CFace` is defined as what?"
    type: choice
    choices:
      - "the orbit of `face` as a list"
      - "`G.face.SameCycle`, Mathlib's relation `∃ i : ℤ, (face ^ i) x = y`"
      - "the set of darts fixed by `face`"
      - "`fun x y => face x = y`"
    answer: 1
    explain: "`abbrev CFace : D → D → Prop := G.face.SameCycle` (and likewise `CEdge`, `CNode`). Upstream's table in the README maps Coq's `cedge`/`cnode`/`cface` to `Equiv.Perm.SameCycle`, which is why no separate orbit theory is needed."
  - q: "Can a hypermap be built from three plain functions rather than permutations?"
    type: choice
    choices:
      - "no, bijectivity must be supplied"
      - "yes on a finite dart type: `ofCancel3 e n f (h : ∀ x, n (f (e x)) = x)` derives bijectivity of all three"
      - "yes, for any dart type"
      - "only if the three functions are involutions"
    answer: 1
    explain: "`noncomputable def ofCancel3 [Finite D] (e n f : D → D) (h : ∀ x, n (f (e x)) = x) : Hypermap D`. The cancellation makes `e` injective and `n` surjective, and `Finite D` upgrades each to a bijection. Upstream notes this is how all the derived maps of the development are built."
  - q: "True or false: in `Hypermap`, `face` is required to have no fixed point."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False — that is an extra condition, not part of the structure. The one-dart hypermap `⟨1, 1, 1, _⟩` on `Unit` is a legitimate `Hypermap`; its `face` fixes its only dart. (It is even planar: its genus is 0. It is not bridgeless and not four-colourable.) Conditions like `Plain` (`edge` a fixed-point-free involution) and `Cubic` live in `Geometry.lean`."
---

## Plain English

A **hypermap** is the development's one data structure. Everything combinatorial in the proof is a statement about hypermaps.

```lean
structure Hypermap (D : Type*) where
  edge : Perm D
  node : Perm D
  face : Perm D
  node_face_edge : node * face * edge = 1
```

Line by line:

- `D` is a type of **darts**. Think of a dart as a directed edge-side: a little arrow sitting on one side of one edge of a map drawn on a surface.
- `edge : Perm D` is a bijection of darts. Its orbits are the **edges** of the map.
- `node : Perm D`, orbits are the **vertices**.
- `face : Perm D`, orbits are the **faces** (the countries).
- `node_face_edge : node * face * edge = 1`, which (Mathlib composes right-to-left) says `node (face (edge x)) = x` for every dart `x`.

That single equation is the whole content. Two of the three permutations determine the third, so a hypermap is really "an arbitrary pair of permutations" — but writing it with three makes the Euler and genus formulae completely symmetric in `edge`, `node` and `face`, which is why Gonthier chose this presentation and why upstream kept it.

### In one breath

Draw a map on a surface. On each edge, put two little arrows, one on each side, pointing opposite ways: those are the darts. Now there are three natural ways to step from one dart to the next. *Hop across the edge* you are sitting on: that is `edge`. *Spin one notch around the vertex* you are pointing at: that is `node`. *Walk one step along the border of the country* you are standing in: that is `face`. Do all three in the right order and you come back to where you started — because stepping across, spinning round, and walking along is a closed little triangle of motion. A hypermap is just those three steps, with that one closure law, and nothing else. Everything the proof says about planar maps is said in that language.

### Darts, concretely

For an ordinary map with `V` vertices, `E` edges and `F` faces drawn on a sphere, the dart count is `2E`. The orbit counts are `V`, `E` and `F`. The `edge` permutation has all orbits of size 2 — that is what `Hypermap.Plain` means (`Geometry.lean`). If in addition every vertex has degree 3 the map is *cubic*. Upstream's `Cube.lean` turns any hypermap into a plain cubic one with six times as many darts, which is how the proof reduces to that case ([fourColorTheorem_of](#/node/fourColorTheorem_of)).

Taking a tetrahedron: `V = 4`, `E = 6`, `F = 4`, so 12 darts, and `2·1 + 12 = 6 + 4 + 4` — the Euler relation, with genus 0. See [Hypermap.genus](#/node/Hypermap.genus).

### Why not a graph?

Because planarity is the point. A graph on its own does not know how it is drawn; a hypermap does — the cyclic order of darts around each vertex *is* the embedding. So "planar" becomes an arithmetic condition on orbit counts ([Hypermap.Planar](#/node/Hypermap.Planar)) rather than a topological one, and the whole four-colour argument becomes finite. That is Gonthier's central design decision, and it is why the Jordan curve theorem appears here as a combinatorial lemma (`Hypermap.Planar.jordan`) rather than as point-set topology.

### Where it sits

Nearly everything: `usedBy` lists 1,515 declarations. Immediately relevant: [Hypermap.genus](#/node/Hypermap.genus) and [Hypermap.Planar](#/node/Hypermap.Planar), [Hypermap.FourColorable](#/node/Hypermap.FourColorable), [Hypermap.MinimalCounterExample](#/node/Hypermap.MinimalCounterExample), and the statement of [discretize](#/node/discretize), which is where hypermaps enter the four-colour proof from the topological side.
