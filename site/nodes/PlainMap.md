---
id: PlainMap
title: "PlainMap: a partial equivalence relation on points"
summary: "A plain map is symmetric and transitive, but **not** required to be reflexive. Points `z` with `z ∉ m z` are uncovered — border points, typically — and for a plain map their region is empty."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "*Partial equivalence relation* is the standard name; it is what you get from an equivalence relation by dropping reflexivity. The Lean never uses the phrase outside the docstrings."
  - "`trans` is stated in the subset form `m z₂ ⊆ m z₁`, which unfolds to `∀ z₃, z₃ ∈ m z₂ → z₃ ∈ m z₁`. That is the usual transitivity, written so that it can be chained with `Set` lemmas."
widgets:
  - type: map-color
    title: "Covered regions and the uncovered borders between them"
    config: { preset: "nonvacuity", colors: 4, show: ["corners", "adjacency"] }
quiz:
  - q: "Which equivalence-relation property does `PlainMap` deliberately *not* require?"
    type: choice
    choices: ["Symmetry", "Transitivity", "Reflexivity", "Antisymmetry"]
    answer: 2
    explain: "The structure has exactly two fields, `symm` and `trans` (RealPlane.lean:117-122). Dropping reflexivity is what lets points lie on no region at all — the borders. `cover m = {z | z ∈ m z}` names the points where reflexivity does hold."
  - q: "`m` is plain and `z ∉ cover m`. What is `m z`?"
    type: choice
    choices: ["`∅`", "`{z}`", "the whole plane", "unconstrained"]
    answer: 0
    explain: "`∅`. Checked in Lean against this build: if `w ∈ m z` then `symm` and `trans` give `z ∈ m z`, contradicting `z ∉ cover m`. This is why `SimpleMap` can demand `IsOpenRegion (m z)` at *every* point — at uncovered ones the region is empty, and `∅` is open."
  - q: "`m` is plain and `(m z₁ ∩ m z₂).Nonempty`. What follows?"
    type: choice
    choices: ["`m z₁ = m z₂`", "`m z₁ ⊆ m z₂`", "`z₁ = z₂`", "nothing"]
    answer: 0
    explain: "`m z₁ = m z₂` — regions of a plain map are equal or disjoint. Checked against this build, via `PlainMap.region_eq` (Finitize.lean:68): a common point `w` gives `m w = m z₁` and `m w = m z₂`."
  - q: "Is `fun _ => Set.univ` a `PlainMap`?"
    type: choice
    choices: ["Yes, and its cover is the whole plane", "Yes, but its cover is empty", "No, it fails symmetry", "No, it fails transitivity"]
    answer: 0
    explain: "Checked against this build: both fields are trivial (`fun _ _ _ => trivial`), and `cover (fun _ => Set.univ) = Set.univ` by `rfl`. It is a legal plain map with exactly one region; it is not a counterexample to anything, since `Adjacent` is then unsatisfiable."
  - q: "`z₂ ∈ m z₁` holds for a plain map. Which points are then covered?"
    type: choice
    choices: ["Only z₁", "Only z₂", "Both z₁ and z₂", "Neither necessarily"]
    answer: 2
    explain: "Both: `PlainMap.mem_cover_left` and `PlainMap.mem_cover_right` (Finitize.lean:72, :76). A plain map relates only covered points to each other."
---

## Plain English

```lean
/-- A plain map: a partial equivalence relation on points. -/
structure PlainMap (m : PlaneMap) : Prop where
  /-- Symmetry. -/
  symm : ∀ z₁ z₂, z₂ ∈ m z₁ → z₁ ∈ m z₂
  /-- Transitivity. -/
  trans : ∀ z₁ z₂, z₂ ∈ m z₁ → m z₂ ⊆ m z₁
```

Read `z₂ ∈ m z₁` as *"`z₁` and `z₂` are in the same country"*. The two fields say that this reading is coherent:

- **symm** — if `z₂` is in `z₁`'s country, then `z₁` is in `z₂`'s country;
- **trans** — if `z₂` is in `z₁`'s country, then everything in `z₂`'s country is in `z₁`'s country.

Together they give `PlainMap.region_eq` (Finitize.lean:68): related points have *literally the same region*, `m z₂ = m z₁`. So the regions of a plain map are pairwise equal or disjoint — they partition the points they cover.

### What is missing, and why

There is no **reflexivity** field. `z ∈ m z` is not assumed. [cover](#/node/cover) names the set of points where it happens to hold, and a plain map says nothing at all about the rest. That is not an oversight; it is how the development models **borders**. A point sitting on the line between two countries belongs to neither, so it should not be in any region — and for a plain map it isn't: its region is exactly `∅` (verified in Lean against this build).

This single design choice explains several things downstream:

| consequence | where |
|---|---|
| `SimpleMap` can demand openness and connectedness at *every* point, because `∅` is both | [SimpleMap](#/node/SimpleMap) |
| the map need not cover the plane | [cover](#/node/cover) |
| region counting only ranges over `cover m` | [AtMostRegions](#/node/AtMostRegions) |
| an uncovered point is never adjacent to anything (`regionClosure ∅ = ∅`) | [Adjacent](#/node/Adjacent) |

### In one breath

A plain map is a way of saying which dots are in the same country, where some dots — the ones on the fences — are in no country at all. The rule is just: same-country is symmetric, and chains.

### Where it sits

`PlainMap` is the `plain` field of [SimpleMap](#/node/SimpleMap), which is the hypothesis of [FourColorTheorem](#/node/FourColorTheorem), and the `plain` field of [Coloring](#/node/Coloring), which governs the colour classes. It is also the hypothesis that makes [Adjacent](#/node/Adjacent) behave: `Adjacent.symm'` (Discretize.lean:665) and `Adjacent.congr` (Finitize.lean:81) — adjacency is symmetric and depends only on the two regions, not on which representative points you picked — are both theorems *about plain maps*, not facts about the definition of `Adjacent` alone.
