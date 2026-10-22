---
id: discretize
title: "Discretisation: a finite plane map becomes a hypermap"
summary: "For every finite simple map of ℝ² there is a finite planar bridgeless hypermap whose four-colourings yield four-colourings of the map — the bridge from topology to combinatorics."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The hypermap is *not* claimed to be the dual of the map, nor to have the same adjacencies. The only thing asserted about it is the one-way implication `G.FourColorable → ColorableWith 4 m`. It may well have extra regions and extra adjacencies; it only has to be *at least* as hard to colour."
  - "`∃ (E : Type) (_ : Finite E) (G : Hypermap E)` — the dart type is existentially quantified in `Type` (universe 0) and is built from grid data, not from the map's regions. Its cardinality is not bounded by anything stated here."
  - "The construction is where almost all the remaining geometry lives: `Grid.lean`, `Matte.lean`, `Approx.lean` and `GridMap.lean`. This node explains the shape of the statement and the five steps of the proof; it does not justify them."
  - "`Hypermap.PlanarBridgeless` means `G.genus = 0` together with `∀ x, ¬ G.CFace x (G.edge x)`. It does *not* include plainness or cubicity; those come later, from the cube construction in [fourColorTheorem_of](#/node/fourColorTheorem_of)."
widgets:
  - type: walkthrough
    title: "The five steps (Discretize.lean, lines 692-810)"
    config:
      steps:
        - text: "1. Transversal: name one point per region"
          lean: |-
            obtain ⟨Nr, mr, hmr, hmrcov⟩ := exists_map_repr hm.simple.plain hm.finite
          note: "mr : Fin Nr → Point with MrProper: each mr i is covered, distinct indices name distinct regions, and every covered point is in some m (mr i). This is where FiniteSimpleMap.finite is used."
          uses: [FiniteSimpleMap, AtMostRegions, cover]
        - text: "2. Adjacency boxes: a grid rectangle per adjacent pair"
          lean: |-
            obtain ⟨s, ab, habP, habmr, habadj⟩ := exists_adjbox hm.simple hmr
          note: "For each adjacent pair of regions, pick a NON-CORNER border point and a rectangle around it small enough that no third region comes near, then approximate all of them by grid rectangles at one common scale s. Distinct pairs get disjoint boxes. This is exactly why `Adjacent` demands a point of `notCorner`."
          uses: [Adjacent, notCorner, border]
          hard: true
        - text: "3. Interpolation: grow a matte inside a region"
          lean: |-
            connected_matte  -- the geometric heart
          note: "Inside an open connected region, any scaled matte (a grid region with a contour) can be grown to a larger one, still inside the region, reaching any prescribed point of it. `hm.isConnected` occurs exactly once in Discretize.lean, at line 626, feeding connected_matte through exists_smatte."
          uses: [IsConnectedRegion, IsOpenRegion]
          hard: true
        - text: "4. Region mattes: one matte per region, touching its boxes"
          lean: |-
            obtain ⟨t, cm, hcmP⟩ := exists_smatte hm.simple hmr habmr
          note: "Iterate step 3 so that region i's matte lies inside m (mr i) and meets the inset of every adjacency box incident to i. Then refine boxes and mattes to a common scale SS = s + t."
        - text: "5. The grid map: a planar bridgeless hypermap"
          lean: |-
            obtain ⟨D, hD, G, hplanar, hbridge, hcolor⟩ := exists_grid_map hABP hCMP hABCM
            refine ⟨D, hD, G, ⟨hplanar, hbridge⟩, fun hfc => ?_⟩
          note: "GridMap.lean turns the three well-formedness conditions (ABProper, CMProper, ABCMProper) into a planar bridgeless hypermap plus `hcolor : G.FourColorable → ∃ k : Fin Nr → Color, ∀ e : AdjIndex Nr, (ab e).Proper → k e.fst ≠ k e.snd` — a colour per region index, distinct across every properly boxed adjacency."
          uses: [Hypermap, Hypermap.PlanarBridgeless, Hypermap.FourColorable]
          hard: true
        - text: "Transport the colouring back to the plane"
          lean: |-
            set kk : PlaneMap := fun z =>
              {u | ∃ i, z ∈ m (mr i) ∧ ∃ j, u ∈ m (mr j) ∧ k0 i = k0 j}
          note: "Two points are the same colour when their regions' representatives got the same Color. Plain, covers no more than m, refines m, separates adjacent regions, and AtMostRegions 4 by picking one representative per colour — so ColorableWith 4 m."
          uses: [Coloring, ColorableWith, Color]
  - type: map-color
    title: "Adjacency and corners: why a corner point is not enough"
    config:
      preset: checkerboard
      colors: 4
      show: [adjacency, corners]
quiz:
  - q: "What does `discretize` assert about the hypermap `G` it produces?"
    type: choice
    choices:
      - "that `G` is the dual of `m`, so colourings correspond exactly"
      - "that `G` is finite, planar and bridgeless, and that *if* `G` is four-colourable then `m` is `ColorableWith 4`"
      - "that `G` is four-colourable"
      - "that `G` has one dart per region of `m`"
    answer: 1
    explain: "`∃ (E : Type) (_ : Finite E) (G : Hypermap E), G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m)`. Only the one-way implication is claimed. Colourability of `G` is supplied separately, by [fourColorTheorem_of](#/node/fourColorTheorem_of)."
  - q: "What does step 2, the choice of adjacency boxes, actually rely on?"
    type: choice
    choices:
      - "connectedness of the regions"
      - "that `Adjacent` regions share a *non-corner* border point"
      - "openness of the regions"
      - "none; step 2 is purely combinatorial"
    answer: 1
    explain: "`Adjacent m z₁ z₂ := z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty` (RealPlane.lean). `exists_adjbox` needs the border point to lie in [notCorner](#/node/notCorner) so that a small rectangle around it meets only those two regions; at a corner where three or more regions meet, no such rectangle exists. Of the `SimpleMap` fields it uses only `plain` (through `not_three_closures`, Discretize.lean:453) — openness is spent in step 3, connectedness in step 4."
  - q: "Where is `IsConnectedRegion` actually used in the proof?"
    type: choice
    choices:
      - "nowhere; it is a redundant hypothesis"
      - "in `connected_matte`, to grow a grid matte inside a region until it reaches a prescribed point"
      - "to prove the hypermap is planar"
      - "to bound the number of regions"
    answer: 1
    explain: "Step 3. Upstream's docstring calls `connected_matte` the geometric heart: *inside an open connected region, any scaled matte can be grown to a larger scaled matte still inside the region and reaching any prescribed point of it.* `hm.isConnected` appears exactly once in `Discretize.lean` (line 626), inside `exists_smatte`. Without connectedness a region could be two blobs that no single matte reaches."
  - q: "`hm : FiniteSimpleMap m` unfolds to which two things?"
    type: choice
    choices:
      - "`SimpleMap m` and `∃ n, AtMostRegions n m`"
      - "`PlainMap m` and `∃ n, AtMostRegions n m`"
      - "`SimpleMap m` and `cover m` is bounded"
      - "`SimpleMap m` and `m` has exactly `n` regions"
    answer: 0
    explain: "`structure FiniteSimpleMap (m : PlaneMap) : Prop where simple : SimpleMap m; finite : ∃ n, AtMostRegions n m` (RealPlane.lean, line 143)."
  - q: "The file ends with an `example` that type-checks `discretize` against something. Against what, and why?"
    type: choice
    choices:
      - "against `FourColorTheorem`, as a sanity check"
      - "against the exact shape of the `discretize` hypothesis of `fourColorTheorem_of`, so the two cannot drift apart"
      - "against the Coq statement"
      - "against `ColorableWith 4`"
    answer: 1
    explain: "The last lines of Discretize.lean: `example : ∀ m : PlaneMap, FiniteSimpleMap m → ∃ (E : Type) (_ : Finite E) (G : Hypermap E), G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m) := discretize`, with the comment that it is a sanity check on the shape required by `fourColorTheorem_of`."
---

## Plain English

**Theorem.** Take any map of the plane with finitely many countries, each country an open connected blob. Then you can build a finite combinatorial gadget — a [hypermap](#/node/Hypermap) — which is planar and bridgeless, and whose four-colourings give you four-colourings of the original map.

This is the only place in the development where the real plane meets combinatorics. Everything above it is topology; everything below it is finite.

```lean
theorem discretize (m : PlaneMap) (hm : FiniteSimpleMap m) :
    ∃ (E : Type) (_ : Finite E) (G : Hypermap E),
      G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m)
```

Reading it carefully:

- `m : PlaneMap`, `hm : FiniteSimpleMap m` — a [simple map](#/node/SimpleMap) (plain, open regions, connected regions) with [finitely many regions](#/node/AtMostRegions).
- `∃ (E : Type) (_ : Finite E)` — a finite type of *darts*, built from grid data. Nothing says how big.
- `G.PlanarBridgeless` — `G.genus = 0` and no face of `G` contains both ends of an edge. See [Hypermap.Planar](#/node/Hypermap.Planar).
- `G.FourColorable → ColorableWith 4 m` — the payload, and note the direction. It is **not** an equivalence. The hypermap only has to be at least as hard to colour as the map.

### In one breath

Lay graph paper over the map. Pick one representative point per country. For each pair of countries that genuinely share a border, find a border point where *only those two* meet (that is what [notCorner](#/node/notCorner) is for), draw a tiny square around it, and shrink the squares until no square touches a third country and no two squares overlap. Now fatten each country into a region made of graph-paper cells — a *matte* — growing it (this needs the country to be connected) until it reaches every one of its border squares. What you have left is a picture made of finitely many squares: a finite planar map on graph paper. Read off its hypermap. A four-colouring of that hypermap assigns a colour to each country, and because every genuinely-adjacent pair shares one of the tiny squares, adjacent countries come out different.

### Where it sits

`FourColor/FourColorTheorem.lean` consists of one theorem whose entire job is to plug this in:

```lean
theorem fourColorTheorem_of_unavoidability
    (unavoidability : ∀ {E : Type} [Finite E] (H : Hypermap E), ¬ H.MinimalCounterExample) :
    FourColorTheorem :=
  fourColorTheorem_of unavoidability discretize
```

So [fourColorTheorem_of](#/node/fourColorTheorem_of) takes two inputs; `discretize` is the second, and [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample) supplies the first. [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) is what lets `discretize` get away with assuming finiteness.

### The Coq comparison

Gonthier's `discretize.v` plus `gridmap.v` do the same five steps. Upstream follows them closely; the deviations are in how grid rectangles and mattes are represented, not in the architecture. This is one of the places upstream did *not* try to be clever — it is a port.
