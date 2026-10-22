---
id: fourColorTheorem_of
title: "The theorem, from unavoidability and discretisation"
summary: "Given that no hypermap is a minimal counter-example and that finite plane maps discretise, the four colour theorem follows: cube, induct on darts, discretise, then compactness."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The two hypotheses are stated inline here rather than as named definitions, so the statement is long. The second is exactly the statement of [discretize](#/node/discretize) — `Discretize.lean` ends with an `example` checking that."
  - "`fourColorTheorem_of` quantifies the hypermap's dart type over `Type` (universe 0), while the companion lemma `Hypermap.fourColorable_of_no_minimalCounterExample` is stated in a universe variable `u`. The induction `colorable_of_card_le` has to stay in one universe, because the minimality field of `MinimalCounterExample` compares cardinalities of types in the same universe `v`."
  - "The induction is on a *bound* `n` on the number of darts, not on the map: `colorable_of_card_le : ∀ n {E} [Finite E] (H : Hypermap E), Nat.card E ≤ n → H.PlanarBridgelessPlainPrecubic → H.FourColorable`. The base case `n = 0` forces `E` empty, and the empty hypermap is four-coloured by the constant `Color.c0`."
widgets:
  - type: walkthrough
    title: "Step through Combinatorial.lean (lines 30-85)"
    config:
      steps:
        - text: "Base case: a hypermap with no darts is four-colourable"
          lean: |-
            exact ⟨fun _ => Color.c0, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
          note: "Nat.card E ≤ 0 with Finite E forces IsEmpty E. Both Coloring conditions are vacuous. Note this makes the empty hypermap four-colourable, which the one-dart hypermap is not."
          uses: [Hypermap.FourColorable, Color]
        - text: "Inductive step: a smallest counter-example would be a minimal one"
          lean: |-
            intro E _ H hcard hgeo
            by_contra hnc
            refine h H ⟨hgeo, hnc, ?_⟩
            intro E' _ H' hgeo' hlt
            exact ih H' (by omega) hgeo'
          note: "If H with at most n+1 darts were planar bridgeless plain precubic and NOT four-colourable, then every strictly smaller such map has at most n darts, hence is four-colourable by induction — so H is a MinimalCounterExample, contradicting the hypothesis."
          link: Hypermap.MinimalCounterExample
          uses: [Hypermap.MinimalCounterExample, Hypermap.PlanarBridgelessPlainPrecubic]
          hard: true
        - text: "Pass from planar bridgeless to planar bridgeless plain precubic, via the cube"
          lean: |-
            refine FourColorable.of_cube G ?_
            have hgeo : (G.cube).PlanarBridgelessPlainPrecubic :=
              ⟨⟨⟨(planar_cube G).mpr hG.planar, (bridgeless_cube G).mpr hG.bridgeless⟩,
                plain_cube G⟩, (cubic_cube G).precubic⟩
            exact colorable_of_card_le h _ _ le_rfl hgeo
          note: "Cube.lean: six copies of each dart give a plain cubic hypermap of the same genus, and colouring the cube colours the original. This is how arbitrary planar bridgeless maps are reduced to the plain/cubic world the discharge argument lives in."
          uses: [Hypermap.PlanarBridgeless, Hypermap.FourColorable]
        - text: "Reduce the plane theorem to the finite plane theorem"
          lean: |-
            refine fourColorTheorem_of_finite fun m hm => ?_
          link: fourColorTheorem_of_finite
          note: "Compactness, by an ultrafilter over the levels of a grid-point exhaustion."
          uses: [fourColorTheorem_of_finite]
        - text: "Discretise the finite map and colour the plane with the hypermap's colouring"
          lean: |-
            obtain ⟨E, _, G, hG, hcol⟩ := discretize m hm
            exact hcol (Hypermap.fourColorable_of_no_minimalCounterExample unavoidability G hG)
          link: discretize
          uses: [discretize, Hypermap.PlanarBridgeless, ColorableWith]
quiz:
  - q: "`fourColorTheorem_of` takes two hypotheses. What are they?"
    type: choice
    choices:
      - "planarity and bridgelessness"
      - "unavoidability (no hypermap is a `MinimalCounterExample`) and discretisation of finite simple maps"
      - "reducibility of the 633 configurations and the seven arity exclusions"
      - "Euler's formula and the Jordan curve property"
    answer: 1
    explain: "`(unavoidability : ∀ {E : Type} [Finite E] (H : Hypermap E), ¬ H.MinimalCounterExample)` and `(discretize : ∀ m : PlaneMap, FiniteSimpleMap m → ∃ (E : Type) (_ : Finite E) (G : Hypermap E), G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m))`. Combinatorial.lean, lines 75-85."
  - q: "What is the induction in `colorable_of_card_le` on?"
    type: choice
    choices:
      - "the genus of the hypermap"
      - "a natural number bound `n` on `Nat.card E`, the number of darts"
      - "the number of faces"
      - "the arity of a chosen dart"
    answer: 1
    explain: "`∀ (n : ℕ) {E : Type u} [Finite E] (H : Hypermap E), Nat.card E ≤ n → H.PlanarBridgelessPlainPrecubic → H.FourColorable`, by `induction n`. A bound, not the map, so the inductive hypothesis applies to *any* smaller map, of any dart type."
  - q: "Why does the proof pass to `G.cube` instead of working with `G` directly?"
    type: choice
    choices:
      - "to make `G` connected"
      - "because the induction needs plain and precubic maps, and `cube` produces a plain cubic map of the same genus whose colourings give colourings of `G`"
      - "to reduce the number of darts"
      - "to make `G` bridgeless"
    answer: 1
    explain: "`discretize` only delivers `PlanarBridgeless`, but `MinimalCounterExample.base` requires `PlanarBridgelessPlainPrecubic`. `Cube.lean` gives `planar_cube`, `bridgeless_cube`, `plain_cube`, `cubic_cube` and `FourColorable.of_cube`, which closes exactly that gap. (`cube` multiplies the darts by six, so it is not a size reduction.)"
  - q: "Is the empty hypermap four-colourable?"
    type: choice
    choices: ["yes", "no", "only if it is planar"]
    answer: 0
    explain: "Yes — vacuously. The base case of `colorable_of_card_le` provides `⟨fun _ => Color.c0, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩`. Contrast the *one-dart* hypermap (all three permutations the identity): there `Coloring.edge` demands `k (edge x) ≠ k x`, i.e. `k x ≠ k x`, so it is not four-colourable — and indeed it is not bridgeless."
  - q: "True or false: `fourColorTheorem_of` contains a kernel computation."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False. The whole of `Combinatorial.lean` is ordinary mathematics: an induction on darts, the cube construction, and two applications. Every computation in the development sits under the two hypotheses of this theorem, or under [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks)."
---

## Plain English

This is the hinge between the two halves of the proof. One half is topology, ending in [discretize](#/node/discretize). The other is combinatorics, ending in "no minimal counter-example". This theorem puts them together.

```lean
theorem fourColorTheorem_of
    (unavoidability : ∀ {E : Type} [Finite E] (H : Hypermap E),
      ¬ H.MinimalCounterExample)
    (discretize : ∀ m : PlaneMap, FiniteSimpleMap m →
      ∃ (E : Type) (_ : Finite E) (G : Hypermap E),
        G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m)) :
    FourColorTheorem
```

Reading it:

- `unavoidability` says that for *every* finite dart type and every hypermap on it, being a [minimal counter-example](#/node/Hypermap.MinimalCounterExample) is impossible. Note the quantifier order: it is a statement about all hypermaps at once, which is what makes the induction below work.
- `discretize` is verbatim the statement of [discretize](#/node/discretize).
- The conclusion is [fourColorTheorem](#/node/fourColorTheorem)'s `FourColorTheorem`.

The proof is four moves:

1. `refine fourColorTheorem_of_finite fun m hm => ?_` — reduce to finite maps by [compactness](#/node/fourColorTheorem_of_finite).
2. `obtain ⟨E, _, G, hG, hcol⟩ := discretize m hm` — turn the finite map into a planar bridgeless hypermap.
3. `Hypermap.fourColorable_of_no_minimalCounterExample unavoidability G hG` — four-colour that hypermap.
4. `exact hcol …` — push the colouring back to the plane.

Step 3 is the interesting one, and it is the rest of `Combinatorial.lean`:

```lean
theorem fourColorable_of_no_minimalCounterExample {D : Type u} [Finite D]
    (G : Hypermap D) (hG : G.PlanarBridgeless) : G.FourColorable
```

It does two things. First it replaces `G` by `G.cube` — six copies of each dart, same genus, still bridgeless, and now *plain* (every edge has exactly two darts) and *cubic* (every vertex has exactly three), which is the world the discharge argument lives in. Then it inducts on the number of darts.

### In one breath

"If there is no *smallest* bad map, there is no bad map." Suppose some planar bridgeless plain precubic hypermap with at most `n+1` darts cannot be four-coloured. Every strictly smaller one can be, by induction. But "cannot be coloured, and everything smaller can" is precisely the definition of a [minimal counter-example](#/node/Hypermap.MinimalCounterExample) — which the hypothesis forbids. So there is no such map. The base case is the empty hypermap, which is four-coloured by giving every one of its zero darts the colour `c0`.

### Where it sits

Called once, by `fourColorTheorem_of_unavoidability` in `FourColor/FourColorTheorem.lean`, which supplies `discretize` and leaves `unavoidability` open; that in turn is called once by [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks), which supplies `unavoidability` from [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample).

Upstream's own comment in this file is honest about what remains: "The Four Colour Theorem follows from two things this development does not yet supply" — a comment written when neither hypothesis was discharged. Both now are.
