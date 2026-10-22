---
id: SimpleMap
title: "SimpleMap: plain, with open connected regions"
summary: "A simple map is a [PlainMap](#/node/PlainMap) all of whose regions are open and connected. There is no finiteness condition and no requirement to cover the plane — this is the sole hypothesis of the theorem."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`isOpen` and `isConnected` are stated at *every* point `z`, not only at covered ones. For a plain map that is free at uncovered points, where `m z = ∅`, since `∅` is both open (`isOpenRegion_empty`) and connected (`isConnectedRegion_empty`)."
  - "`simpleMap_iff` translates the structure into Mathlib's `IsOpen` and `IsPreconnected` — *pre*connected, because the empty region must qualify. Mathlib's `IsConnected` additionally demands nonemptiness and would make the statement false."
  - "The four-region witness showing the hypothesis is satisfiable, and `4` tight, is in `FourColor/Nonvacuity.lean`. That module was **not** built on this box; the claim is read from its source, not re-checked here."
widgets:
  - type: map-color
    title: "Four pairwise adjacent regions (the Nonvacuity witness)"
    config: { preset: "nonvacuity", colors: 4, show: ["adjacency", "connected", "solve"] }
  - type: map-color
    title: "Why connectedness is required: a two-piece empire"
    config: { preset: "islands", colors: 4, show: ["connected", "adjacency"] }
quiz:
  - q: "Which of these does `SimpleMap m` **not** require?"
    type: choice
    choices: ["that m be symmetric and transitive", "that every region be open", "that every region be connected", "that m have finitely many regions"]
    answer: 3
    explain: "The structure has exactly three fields: `plain`, `isOpen`, `isConnected` (RealPlane.lean:134-141). Finiteness is the extra field of the separate `FiniteSimpleMap` (RealPlane.lean:144-148), used only for the intermediate `FourColorTheoremFinite`."
  - q: "`simpleMap_iff` reads `SimpleMap m ↔ PlainMap m ∧ (∀ z, IsOpen (m z)) ∧ ∀ z, IsPreconnected (m z)`. Why `IsPreconnected` and not `IsConnected`?"
    type: choice
    choices: ["They are the same in Mathlib", "Because `IsConnected` also demands nonemptiness, and uncovered points have `m z = ∅`", "Because the regions are open", "Because the plane is connected"]
    answer: 1
    explain: "Mathlib's `IsConnected s` is `s.Nonempty ∧ IsPreconnected s`. Since `isConnected` is demanded at every point and uncovered points have the empty region, only the preconnected form can hold. RealPlaneMathlib.lean:51-59."
  - q: "Is `fun _ => (∅ : Region)` a `SimpleMap`?"
    type: choice
    choices: ["Yes, and it is trivially 4-colourable", "No, it fails `isConnected`", "No, it fails `plain`", "Only if the plane is excluded"]
    answer: 0
    explain: "All three fields hold vacuously or by `isOpenRegion_empty` / `isConnectedRegion_empty`. It covers nothing, so `AtMostRegions 0` holds of it. Degenerate instances like this are why the theorem needs `FourColor/Nonvacuity.lean` to show it is not vacuous."
  - q: "Does `SimpleMap m` say anything about the points *not* in `cover m`?"
    type: choice
    choices: ["Nothing at all", "That m z is open and connected there too — which is automatic, since m z = ∅", "That they are borders", "That there are none"]
    answer: 1
    explain: "The two field statements are `∀ z, …` with no restriction to `cover m`, so they do apply at uncovered points — but for a plain map `m z = ∅` there (checked against this build), and `∅` is open and connected."
  - q: "The hypothesis `SimpleMap m` is needed. If it were dropped, which part of the theorem would break first?"
    type: choice
    choices: ["Nothing; it is a convenience", "Connectedness: an *empire* with separated pieces can force more than four colours", "Openness: closed regions are easier", "Plainness: the colouring would still work"]
    answer: 1
    explain: "Connectedness is the classical reason the four colour theorem is about *maps* and not arbitrary set systems. Allow a country two disjoint pieces that must share a colour and four colours no longer suffice: twelve are needed, and twelve are enough (Heawood's empire problem; Jackson and Ringel for general *m*-pires, where the answer is 6*m*). Only with no bound at all on the number of pieces does no fixed number of colours work. (Literature, stated here as background, not as something this Lean file proves.)"
---

## Plain English

```lean
/-- A simple map: plain, with open connected regions. -/
structure SimpleMap (m : PlaneMap) : Prop where
  /-- The underlying plain map. -/
  plain : PlainMap m
  /-- Each region is open. -/
  isOpen : ∀ z, IsOpenRegion (m z)
  /-- Each region is connected. -/
  isConnected : ∀ z, IsConnectedRegion (m z)
```

Three conditions on a [plane map](#/node/PlaneMap), and that is the entire hypothesis of the Four Colour Theorem as stated here.

1. **`plain`** — [PlainMap](#/node/PlainMap) `m`: *same country as* is symmetric and transitive. Regions are therefore equal or disjoint, and points not in their own region (`z ∉ m z`) belong to no country: these are the borders.
2. **`isOpen`** — every region is [open](#/node/IsOpenRegion): a country contains none of its own boundary, so every inhabitant has a rectangle of compatriots around them.
3. **`isConnected`** — every region is [connected](#/node/IsConnectedRegion): a country is one piece.

The `∀ z` in the last two ranges over *all* points of the plane, uncovered ones included. That costs nothing: a plain map sends uncovered points to `∅`, which is open and connected.

### In one breath

A simple map is a way of carving the plane into countries where each country is a single open blob, the blobs don't overlap, and the fences between them belong to nobody.

### What is **not** required

| not required | consequence |
|---|---|
| finitely many regions | the theorem covers infinite maps directly; the finite case is `FiniteSimpleMap` and [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) bridges the two by compactness |
| covering the plane | `cover m` can be anything, including `∅` |
| bounded, smooth, polygonal, or Jordan-curve boundaries | the boundary is never mentioned; only closures are, via [regionClosure](#/node/regionClosure) |
| nonempty regions | `fun _ => ∅` is a legal simple map |

The absence of boundary regularity is worth dwelling on. Classical statements of the theorem fuss about what a *country* may look like; here the work is done instead by [notCorner](#/node/notCorner), which restricts which touching points count as genuine [adjacency](#/node/Adjacent). Wild boundaries are permitted; they simply produce fewer adjacencies.

### Agreement with Mathlib

```lean
theorem simpleMap_iff (m : PlaneMap) :
    SimpleMap m ↔ PlainMap m ∧ (∀ z, IsOpen (m z)) ∧ ∀ z, IsPreconnected (m z)
```

RealPlaneMathlib.lean:51. The openness half is `isOpenRegion_iff`, unconditional. The connectedness half uses `isConnectedRegion_iff_isPreconnected`, which needs the region to be open — available here because the `isOpen` field supplies it. So a reader who trusts Mathlib's topology can read the hypothesis in Mathlib's vocabulary, and a reader who trusts nothing but `<` on `ℝ` can read it in the elementary one. `#print axioms simpleMap_iff` on this box reports `[propext, Classical.choice, Quot.sound]`.

### Where it sits

`SimpleMap` is the antecedent of [FourColorTheorem](#/node/FourColorTheorem):

```lean
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m
```

and the hypothesis of [discretize](#/node/discretize), the step that turns a map of the plane into a finite combinatorial object. `FourColor/Nonvacuity.lean` exhibits one: the open unit square, the strip to its right, the quadrant above, and the complement of the closed first quadrant — four open connected regions, pairwise [adjacent](#/node/Adjacent), hence not `ColorableWith 3`. That file is not part of the build performed on this box.
