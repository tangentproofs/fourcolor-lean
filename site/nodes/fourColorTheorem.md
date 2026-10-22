---
id: fourColorTheorem
title: "The four colour theorem"
summary: "Every simple map of the real plane — a partial equivalence relation on ℝ² whose classes are open and connected — can be coloured with four colours."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "**Not re-checked on this box.** `FourColor/Complete.lean` and the 633 reducibility certificates (`FourColor.Bulk.Cfg.*`, `FourColor.Mask.*`, `FourColor.Reduce.All`) were *not* built here: one certificate module peaks at about 20 GB of RAM and this machine has 15 GB. The claim that `fourColorTheorem` depends only on `[propext, Classical.choice, Quot.sound]` and contains no `sorry` is upstream's, from upstream's build. What was re-checked here is the mathematics layer: `FourColor.Main` (60 modules), including `fourColorTheorem_of_checks`, `fourColorTheorem_of_unavoidability`, `fourColorTheorem_of_finite`, `discretize`, `redpartSound_theRedpart` and `Hypermap.not_minimalCounterExample`, all of which print exactly those three axioms."
  - "**Every computation is `decide +kernel`, not `native_decide`.** That matters: `native_decide` would make the Lean *compiler* part of the trusted base, while `decide +kernel` makes the kernel evaluate the computation itself. A source grep finds no `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `partial`, `opaque` or `implemented_by` anywhere in the committed sources."
  - "**The statement is over Mathlib's `ℝ`.** Gonthier's Coq proof states it over an arbitrary model of the reals and proves the models isomorphic; here `ℝ` is fixed to Mathlib's. `FourColor/RealPlaneMathlib.lean` proves the statement's three elementary topological notions agree with Mathlib's (`isOpenRegion_iff`, `regionClosure_eq`, and `isConnectedRegion_iff_isPreconnected` **for open regions**), and `simpleMap_iff` restates the whole hypothesis in Mathlib vocabulary."
  - "**Two Coq results are deliberately not ported**, because nothing uses them: `Jordan_planar` and `Jordan_WalkupE`, the direction Jordan → planar. The direction the proof needs, `Hypermap.Planar.jordan`, is proved."
  - "**Upstream was written with heavy AI use.** Upstream's README says Claude Fable 5.1 produced essentially all of the Lean, the certificate engines and the generators, and asks readers not to take the theorem on the author's or the model's authority. This site is an informalization by another AI agent and is itself unreviewed (`review: draft`)."
  - "The history below (Kempe, Appel–Haken 1976, Robertson–Sanders–Seymour–Thomas 1997, Gonthier 2005) is literature background. None of it is stated in the Lean."
widgets:
  - type: walkthrough
    title: "The whole chain, from Complete.lean down to the certificates"
    config:
      steps:
        - text: "The theorem is one application of fourColorTheorem_of_checks to eight computations"
          lean: |-
            theorem fourColorTheorem : FourColorTheorem :=
              fourColorTheorem_of_checks reducibility
                exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
          note: "Complete.lean, lines 43-45. Its own comment: nothing here is mathematics. Each of the eight arguments is a kernel computation."
          link: fourColorTheorem_of_checks
          uses: [fourColorTheorem_of_checks, Reducibility, ExcludedArity]
        - text: "Input 1 of 8: every one of the 633 configurations is reducible"
          lean: |-
            theorem theConfigs_length : theConfigs.length = 633 := by decide +kernel

            theorem reducibility : Reducibility := by
              unfold Reducibility
              rw [theConfigs_length]
              exact reducible_all
          note: "reducible_all : ReducibleInRange 0 633 theConfigs comes from the generated module FourColor.Reduce.All, which chains the 633 per-configuration certificates. The length has to go through decide +kernel: rfl would unfold the whole literal list."
          uses: [theConfigs, Reducibility, CfReducible]
          hard: true
        - text: "Inputs 2-8: the seven presentation scripts, one per hub arity"
          lean: |-
            theorem exclude5 : ExcludedArity (RedpartSound theRedpart) 5
            ...
            theorem exclude11 : ExcludedArity (RedpartSound theRedpart) 11
          note: "Present5.lean … Present11.lean, generated from Coq's present5.v … present11.v. 405 generated modules, including 339 `…Chk…` modules of hubcap checks, each a decide +kernel computation in its own declaration so the kernel can release memory between them; upstream's cost table counts 406, adding the hand-written Present.lean."
          link: ExcludedArity
          uses: [ExcludedArity]
          hard: true
        - text: "Main.lean: turn reducibility into soundness of the reducibility test, then collate"
          lean: |-
            fourColorTheorem_of_unavoidability fun H =>
              Hypermap.not_minimalCounterExample (G := H) (redpartSound_theRedpart hred)
                e5 e6 e7 e8 e9 e10 e11
          note: "redpartSound_theRedpart (RedpartSound.lean) converts `all 633 configurations are reducible` into `a part the test accepts fits no dart of a minimal counter-example`."
          link: Hypermap.not_minimalCounterExample
          uses: [Hypermap.not_minimalCounterExample]
        - text: "Unavoidability: no hypermap is a minimal counter-example"
          lean: |-
            obtain ⟨x, hx⟩ := G.posz_dscore hgeo
            have hlo : 5 ≤ G.arity x := hmin.pentagonal x
            have hhi : G.arity x < 12 := G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num)
            interval_cases h : G.arity x
          note: "Unavoidability.lean. A planar plain cubic connected map has a positively charged face; pentagonality bounds its arity below by 5, and the discharge bound bounds it above by 11. Seven cases, seven presentations."
          link: Hypermap.not_minimalCounterExample
          uses: [Hypermap.dscore1_le_five, Hypermap.MinimalCounterExample]
        - text: "FourColorTheorem.lean: discharge the discretisation hypothesis"
          lean: |-
            theorem fourColorTheorem_of_unavoidability
                (unavoidability : ∀ {E : Type} [Finite E] (H : Hypermap E), ¬ H.MinimalCounterExample) :
                FourColorTheorem :=
              fourColorTheorem_of unavoidability discretize
          link: discretize
          uses: [discretize, fourColorTheorem_of]
        - text: "Combinatorial.lean: from no-minimal-counter-example to the plane"
          lean: |-
            refine fourColorTheorem_of_finite fun m hm => ?_
            obtain ⟨E, _, G, hG, hcol⟩ := discretize m hm
            exact hcol (Hypermap.fourColorable_of_no_minimalCounterExample unavoidability G hG)
          note: "Two steps hide here: pass to the cube construction (plain and cubic, same genus) and induct on the number of darts, since a smallest counter-example would be a minimal one."
          link: fourColorTheorem_of
          uses: [fourColorTheorem_of, Hypermap.MinimalCounterExample]
        - text: "Finitize.lean: compactness, by an ultrafilter"
          lean: |-
            theorem fourColorTheorem_of_finite (h : FourColorTheoremFinite) : FourColorTheorem :=
              fun _ hm => compactness_extension h hm
          note: "Coq avoids choice here and builds the limit colouring as a chain of lexicographically minimal prefix colourings, some 250 lines. With Mathlib's choice available, an ultrafilter refining Filter.atTop picks the limit colour of each grid point directly."
          link: fourColorTheorem_of_finite
          uses: [fourColorTheorem_of_finite]
        - text: "Discretize.lean: from a finite plane map to a planar bridgeless hypermap"
          lean: |-
            theorem discretize (m : PlaneMap) (hm : FiniteSimpleMap m) :
                ∃ (E : Type) (_ : Finite E) (G : Hypermap E),
                  G.PlanarBridgeless ∧ (G.FourColorable → ColorableWith 4 m)
          note: "The geometric heart: a transversal of the regions, an adjacency box around a non-corner border point of each adjacent pair, grid mattes grown inside each region, and then a grid hypermap."
          link: discretize
          uses: [discretize]
          hard: true
  - type: map-color
    title: "Four regions that really need four colours (FourColor/Nonvacuity.lean)"
    config:
      preset: nonvacuity
      colors: 4
      show: [adjacency, solve]
quiz:
  - q: "What exactly does `FourColorTheorem` quantify over?"
    type: choice
    choices:
      - "every finite simple map of the plane"
      - "every simple map of the plane, finite or not"
      - "every planar graph with finitely many vertices"
      - "every map drawn inside a rectangle"
    answer: 1
    explain: "`def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m` (RealPlane.lean). There is no finiteness hypothesis; the finite case is `FourColorTheoremFinite`, and [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) bridges the two by compactness."
  - q: "`fourColorTheorem` is `fourColorTheorem_of_checks` applied to how many arguments, and what are they?"
    type: choice
    choices:
      - "one: the discretisation theorem"
      - "eight: reducibility of the 633 configurations, plus one excluded-arity theorem for each of the hub arities 5 to 11"
      - "seven: one per configuration family"
      - "633: one per configuration"
    answer: 1
    explain: "Complete.lean: `fourColorTheorem_of_checks reducibility exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11`. Eight arguments, each discharged by a kernel computation."
  - q: "Which of these is part of the trusted base of `fourColorTheorem` as upstream built it?"
    type: choice
    choices:
      - "the Lean compiler, because the computations use `native_decide`"
      - "the Lean kernel only; every computation is `decide +kernel`"
      - "an external SAT solver"
      - "the certificate generator scripts in `scripts/`"
    answer: 1
    explain: "Upstream uses `decide +kernel` throughout (roughly 50,000 uses) and no `native_decide`, so the kernel evaluates the computations itself. The generator scripts are untrusted: their output is kernel-checked against the soundness theorems in `FourColor/Bulk/` and `FourColor/Mask*.lean`."
  - q: "True or false: this site's maintainers re-verified the 633 reducibility certificates on this machine."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False, and the caveats say so. `FourColor.Bulk.Cfg.*`, `FourColor.Mask.*`, `FourColor.Reduce.All` and `FourColor.Complete` were not built here — one certificate module peaks near 20 GB and this box has 15 GB. Only `FourColor.Main`'s 60-module closure and the presentations for arities 5, 6, 9, 10 and 11 were re-checked."
  - q: "Does the Lean statement rule out the theorem being vacuously true (no two regions ever `Adjacent`)?"
    type: choice
    choices:
      - "yes, `FourColorTheorem` itself asserts that some map needs four colours"
      - "no, but `FourColor/Nonvacuity.lean` exhibits four pairwise adjacent regions and proves that map is not `ColorableWith 3`"
      - "no, and nothing in the development addresses it"
      - "yes, because `ColorableWith` requires exactly four colour classes"
    answer: 1
    explain: "`FourColorTheorem` is a bare universal statement; it would be provable by a constant colouring if `Adjacent` were unsatisfiable. `FourColor/Nonvacuity.lean` rules that out with a witness (the open unit square, the strip right of it, the quadrant above, and the complement of the closed first quadrant) and proves `¬ ColorableWith 3 M`. That file was not built on this box either."
  - q: "`4` in `ColorableWith 4 m` bounds what?"
    type: choice
    choices:
      - "the number of regions of `m`"
      - "the number of colour classes of the colouring `k`, via `AtMostRegions 4 k`"
      - "the number of border points"
      - "the number of connected components of the plane"
    answer: 1
    explain: "`def ColorableWith (n : ℕ) (m : PlaneMap) : Prop := ∃ k, Coloring m k ∧ AtMostRegions n k` (RealPlane.lean). The bound is on the regions of the *colouring* `k`, i.e. the colour classes."
---

## Plain English

**Theorem.** Every map you can draw in the plane can be coloured with four colours so that no two regions sharing a stretch of border get the same colour.

Reading the Lean line by line. The statement is `FourColorTheorem`, defined in `FourColor/RealPlane.lean`:

```lean
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m
```

- A [PlaneMap](#/node/PlaneMap) is just a relation on points of ℝ²: `m z` is the set of points "in the same region as `z`".
- [SimpleMap](#/node/SimpleMap) `m` asks for three things: `m` is a [PlainMap](#/node/PlainMap) (a *partial* equivalence relation — symmetric and transitive, but not everywhere reflexive, so some points need not be in any region at all), every region `m z` is [open](#/node/IsOpenRegion), and every region is [connected](#/node/IsConnectedRegion).
- [ColorableWith](#/node/ColorableWith) `4 m` says there is another plain map `k` — the colouring — that covers no more than `m`, is coarser than `m` (so each region of `m` gets one colour), gives [Adjacent](#/node/Adjacent) regions different colours, and has [at most four](#/node/AtMostRegions) classes.

And `fourColorTheorem`, in `FourColor/Complete.lean`, is a term, not a tactic proof:

```lean
theorem fourColorTheorem : FourColorTheorem :=
  fourColorTheorem_of_checks reducibility
    exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
```

### In one breath

Suppose some map needed five colours. Shrink it to the smallest such map. Shrink it further: approximate it by a finite combinatorial gadget (a [hypermap](#/node/Hypermap)), make every edge have exactly two sides and every corner a meeting of exactly three countries (that is the *cube* construction: plain and cubic), and you get a *minimal counter-example* — the smallest planar map that is not four-colourable. Now play a counting game: give every country a charge of `10 × (6 − number of its sides)`, and Euler's formula says the charges add up to 120, so somebody is in credit. Pass charge around by a fixed list of 71 rules; somebody is still in credit, and a positively charged country must have between five and eleven sides. For each of those seven cases, a mechanical case analysis shows the neighbourhood of that country must contain one of 633 specific patches of map. And each of those 633 patches is *reducible*: if it appeared, you could four-colour a smaller map and then repair the colouring (by swapping colours along Kempe chains) to four-colour the original — contradicting minimality. So the smallest counter-example doesn't exist, so there is none.

That is Gonthier and Werner's architecture, which is Robertson–Sanders–Seymour–Thomas's architecture, which is Appel and Haken's architecture. (Literature, not Lean: Kempe's 1879 "proof" stood for eleven years; Appel–Haken 1976 was the first real one; RSST 1997 cut it down; Gonthier's 2005 Coq formalisation is what this development follows.)

### Where it sits

This is the root. Everything else in the site hangs below it. The chain down is:

[fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks) → `fourColorTheorem_of_unavoidability` → [fourColorTheorem_of](#/node/fourColorTheorem_of), which uses [discretize](#/node/discretize) and [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite), and on the other branch [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample), which rests on [Hypermap.dscore1_le_five](#/node/Hypermap.dscore1_le_five), the seven [ExcludedArity](#/node/ExcludedArity) scripts, and `redpartSound_theRedpart` — which in turn needs [Reducibility](#/node/Reducibility): all 633 entries of [theConfigs](#/node/theConfigs) are [CfReducible](#/node/CfReducible).

The walkthrough above steps through exactly that, with the Lean of each link.

### What the numbers cost

Upstream's own table, for the 821 modules of the development:

| | modules | core-hours |
|---|---:|---:|
| discharging presentations | 406 | 3.9 |
| reducibility certificates | 349 | 3.5 |
| the mathematics | 65 | 0.1 |

The mathematics is nearly free. The rest is the kernel checking computations — which is the honest shape of this theorem, and has been since 1976.
