---
id: FourColorTheorem
title: "The statement: every simple map is four-colourable"
summary: "`FourColorTheorem` is the `Prop` `∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m`. No finiteness, no boundedness, no smoothness — any plain map of the plane with open connected regions."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`FourColorTheorem` is a **def of type `Prop`**, not a theorem. The theorem is `fourColorTheorem : FourColorTheorem` in `FourColor/Complete.lean`, proved as `fourColorTheorem_of_checks reducibility exclude5 … exclude11`."
  - "Upstream reports that `fourColorTheorem` depends only on `[propext, Classical.choice, Quot.sound]` and that no declaration has a `sorry`. On **this** box only the mathematics layer (`FourColor.Main`, 60 modules) was built and checked; `exclude5`, `exclude6`, `exclude9`, `exclude10` and `exclude11` (Present5/6/9/10/11, 149 modules) were also built here and print the same three axioms; Present7 and Present8 were not (a check module peaks at 9.2 GB); the 633 reducibility certificates and `FourColor.Complete` itself were **not** — one certificate module peaks above this machine's memory. So the axiom claim for the top-level theorem is upstream's, re-checked here only for `fourColorTheorem_of_checks` and the other `Main`-closure results."
  - "Appel–Haken (1976), Robertson–Sanders–Seymour–Thomas (1997) and Gonthier–Werner's Coq proof (2005) are literature background, not statements this Lean file makes. This development follows the Coq proof's architecture but is a separate Lean 4 formalisation with a new reducibility certificate framework."
  - "That the statement is not vacuous — that `Adjacent` is satisfiable and `4` is tight — is proved in `FourColor/Nonvacuity.lean`, which is not part of the build done on this box."
widgets:
  - type: map-color
    title: "Four pairwise adjacent regions: four colours, and no fewer"
    config: { preset: "nonvacuity", colors: 4, editable: true, show: ["adjacency", "solve", "corners"] }
  - type: outline
    title: "Reading the statement, outside in"
    config:
      steps:
        - text: "`∀ m : PlaneMap` — any assignment of a region to every point."
          link: "#/node/PlaneMap"
        - text: "`SimpleMap m` — plain (symmetric, transitive), every region open, every region connected."
          link: "#/node/SimpleMap"
        - text: "`ColorableWith 4 m` — `∃ k, Coloring m k ∧ AtMostRegions 4 k`."
          link: "#/node/ColorableWith"
        - text: "`Coloring m k` — k plain, covers no more than m, each region one colour, neighbours differ."
          link: "#/node/Coloring"
        - text: "`Adjacent m z₁ z₂` — different regions sharing a **non-corner** border point."
          link: "#/node/Adjacent"
          hard: true
        - text: "`AtMostRegions 4 k` — four representative points catch every coloured point."
          link: "#/node/AtMostRegions"
quiz:
  - q: "Which hypothesis does `FourColorTheorem` **not** make about `m`?"
    type: choice
    choices: ["that m is plain", "that every region is open", "that every region is connected", "that m has finitely many regions"]
    answer: 3
    explain: "The hypothesis is `SimpleMap m`, whose three fields are `plain`, `isOpen`, `isConnected` (RealPlane.lean:134-141). Finiteness appears only in `FiniteSimpleMap` and the intermediate `FourColorTheoremFinite`; `fourColorTheorem_of_finite` (Finitize.lean:396) bridges the two by compactness."
  - q: "`FourColorTheorem` is …"
    type: choice
    choices: ["a theorem proved in RealPlane.lean", "a `def` of type `Prop`, proved later as `fourColorTheorem`", "an axiom", "a structure"]
    answer: 1
    explain: "`def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m` (RealPlane.lean:189). The proof is `theorem fourColorTheorem : FourColorTheorem := fourColorTheorem_of_checks reducibility exclude5 … exclude11` in Complete.lean:43."
  - q: "Suppose someone exhibited a simple map of the plane with five pairwise adjacent regions. What would follow?"
    type: choice
    choices: ["Nothing, five regions is fine", "The theorem would be contradicted: by pigeonhole such a map is not `ColorableWith 4`", "The map would have to be infinite", "The regions would have to be disconnected"]
    answer: 1
    explain: "`Nonvacuity.not_colorable` (Nonvacuity.lean:96) shows `n+1` pairwise adjacent regions defeat `ColorableWith n`. With five, `ColorableWith 4` fails, contradicting the theorem — so no such simple map exists. With four it is satisfiable, which is exactly what `Nonvacuity.lean` builds, making `4` tight."
  - q: "Does the theorem hand you a colouring you can compute?"
    type: choice
    choices: ["Yes, `ColorableWith` is a function", "No: `ColorableWith` is an existential, and the proof uses `Classical.choice`"]
    answer: 1
    explain: "`ColorableWith n m := ∃ k, Coloring m k ∧ AtMostRegions n k` (RealPlane.lean:182) is a `Prop`. `Classical.choice` is among the three axioms the development reports. The *reducibility certificates* inside the proof are computational, but they are `decide +kernel` checks, not a colouring algorithm."
  - q: "Where does the elementary topology of the statement get reconciled with Mathlib's?"
    type: choice
    choices: ["Nowhere; the two are kept apart", "`isOpenRegion_iff` and `regionClosure_eq` in RealPlane.lean, and `isConnectedRegion_iff_isPreconnected` plus `simpleMap_iff` in RealPlaneMathlib.lean", "In Mathlib itself", "In the certificate files"]
    answer: 1
    explain: "The first two are unconditional (RealPlane.lean:87, :104). The connectedness one needs `(hr : IsOpenRegion r)` (RealPlaneMathlib.lean:37), which `simpleMap_iff` (RealPlaneMathlib.lean:51) supplies from the `isOpen` field. The RealPlaneMathlib docstring notes that nothing in the proof depends on that file; it exists so the statement can be read either way."
---

## Plain English

```lean
/-- **The Four Colour Theorem**: every simple map of the real plane can be
coloured with four colours.  This is the goal of the development; the reference
derives it from `four_color_finite` by a compactness argument. -/
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m
```

One line, three pieces, and the file it lives in is 195 lines long and imports three Mathlib topology modules. That is the point: the *statement* is meant to be checkable by hand.

- **`∀ m : PlaneMap`** — for every [assignment of a region to every point](#/node/PlaneMap). No restriction of any kind is built into the type.
- **`SimpleMap m →`** — assume only this: `m` is [plain](#/node/PlainMap) (symmetric and transitive, so its regions partition the points it [covers](#/node/cover)), every region is [open](#/node/IsOpenRegion), and every region is [connected](#/node/IsConnectedRegion).
- **`ColorableWith 4 m`** — then there is a [colouring](#/node/Coloring) `k` with [at most four](#/node/AtMostRegions) colour classes: a coarser plain map on the same covered points, never splitting a country, never giving two [adjacent](#/node/Adjacent) countries the same class.

### In one breath

However you divide the plane into countries — each country a single open blob, the fences belonging to nobody — you can paint them with four colours so that no two countries sharing a stretch of fence are the same colour.

### What makes the statement non-trivial

Two ways a formal statement like this could be empty, and how each is closed off:

1. **If no two regions were ever `Adjacent`**, the `adjacent` field of [Coloring](#/node/Coloring) would constrain nothing and *paint everything one colour* would prove the theorem. `FourColor/Nonvacuity.lean` rules this out with four explicit regions — the open unit square, the strip to its right, the quadrant above, and the complement of the closed first quadrant — proved pairwise adjacent.
2. **If `AtMostRegions 4` did not really bound the colour classes**, the `4` would be decoration. The same file rules this out by pigeonhole: those four pairwise adjacent regions give `¬ ColorableWith 3 M`, so the constant is tight. It then instantiates the theorem at `M` (`applies : ColorableWith 4 M`).

Also worth noticing: there is **no finiteness hypothesis**. The theorem is about arbitrary simple maps of the plane, including ones with infinitely many countries. The finite case is a separate `Prop`, `FourColorTheoremFinite`, and [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) derives the general one from it by a compactness argument.

### Where it sits

Working from this statement down into the proof:

| step | what it does |
|---|---|
| [fourColorTheorem](#/node/fourColorTheorem) | the theorem itself, Complete.lean:43 |
| [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks) | the theorem granted two computations: [Reducibility](#/node/Reducibility) and the seven [ExcludedArity](#/node/ExcludedArity) facts |
| [fourColorTheorem_of](#/node/fourColorTheorem_of) | granted unavoidability and discretisation (Combinatorial.lean:76) |
| [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) | compactness: the finite case implies the general one (Finitize.lean:396) |
| [discretize](#/node/discretize) | a finite simple map of the plane becomes a finite planar bridgeless [Hypermap](#/node/Hypermap) (Discretize.lean:696) |
| [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample) | the combinatorial core: no minimal counterexample exists |

Everything above `discretize` is plane topology; everything below it is finite combinatorics, where the [reducibility](#/node/Reducibility) certificates for the 633 configurations of [theConfigs](#/node/theConfigs) and the discharging argument live.

### On trust

Upstream (Chris Emery, [corun1024/4ct](https://github.com/corun1024/4ct), MIT, vendored here at commit `3db71e0`) states that the development has no `sorry` and that `fourColorTheorem` depends only on `propext`, `Classical.choice` and `Quot.sound`. The source contains no `native_decide`, no `axiom`, no `unsafe`, no `opaque`: every computation is `decide +kernel`, which the Lean kernel evaluates itself rather than trusting compiled code.

This site's maintainers rebuilt and re-checked the mathematics layer on one machine — `FourColor.Main` and its 60-module closure, where `#print axioms fourColorTheorem_of_checks` does report exactly those three axioms — plus five of the seven presentations (`exclude5`, `exclude6`, `exclude9`, `exclude10`, `exclude11`), but **not** Present7/Present8, the 633 certificate modules nor `FourColor.Complete`, which exceed the machine's memory. Upstream also asks readers not to take the development on authority; it was written with heavy AI assistance. Treat the top-level axiom claim as upstream's, independently checkable by anyone with a large enough machine.
