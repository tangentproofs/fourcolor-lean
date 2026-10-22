---
id: PlaneMap
title: "PlaneMap: a region attached to every point"
summary: "`PlaneMap` abbreviates `Point → Region`, i.e. a binary relation on points written `z₂ ∈ m z₁`. The type assumes nothing at all; the conditions arrive in `PlainMap` and `SimpleMap`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "Reading `m z` as *the country containing z* is the intended picture, but the type does not enforce it. Nothing says `z ∈ m z`, nothing says the regions are disjoint, nothing says they are nice. Those come from [PlainMap](#/node/PlainMap) and [SimpleMap](#/node/SimpleMap)."
  - "A `PlaneMap` is a curried relation `Point → Point → Prop`, not a partition and not a colouring function into a finite palette. Counting regions is done separately by [AtMostRegions](#/node/AtMostRegions)."
widgets:
  - type: map-color
    title: "Draw your own map"
    config: { preset: "blank", editable: true, colors: 4, show: ["adjacency"] }
quiz:
  - q: "`PlaneMap` unfolds to which type?"
    type: choice
    choices: ["`Set Point`", "`Point → Set Point`", "`Point → Point`", "`Set (Point × Point)`"]
    answer: 1
    explain: "`abbrev PlaneMap := Point → Region` and `abbrev Region := Set Point`, so `PlaneMap = Point → Set Point`. `#print PlaneMap` gives `@[reducible] def FourColor.PlaneMap : Type := Point → Region`."
  - q: "Which conditions does the *type* `PlaneMap` impose on `m`?"
    type: choice
    choices: ["Symmetry and transitivity", "That every point is in its own region", "That the regions are open", "None"]
    answer: 3
    explain: "None. Symmetry and transitivity are the two fields of the separate structure `PlainMap` (RealPlane.lean:117-122); openness and connectedness are fields of `SimpleMap` (RealPlane.lean:134-141)."
  - q: "Which of these is a legal `PlaneMap`?"
    type: choice
    choices: ["`fun _ => ∅`", "`fun z => {z}`", "`fun _ => Set.univ`", "All three"]
    answer: 3
    explain: "All three have type `Point → Set Point`. Checked against this build: `fun _ => Set.univ` is even a `PlainMap`, with `cover (fun _ => Set.univ) = Set.univ` by `rfl`. `fun _ => ∅` is a `SimpleMap` whose cover is empty."
  - q: "True or false: `m z₁ = m z₂` and `z₂ ∈ m z₁` say the same thing for an arbitrary `PlaneMap`."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False in general. They coincide only once `m` is plain and `z₁` is covered: `PlainMap.region_eq` (Finitize.lean:68) derives `m z₂ = m z₁` from `z₂ ∈ m z₁`, using both `symm` and `trans`."
---

## Plain English

```lean
/-- A map: a relation on points.  A *plain* map is a partial equivalence
relation, whose classes are its regions. -/
abbrev PlaneMap := Point → Region
```

A **plane map** `m` takes a [point](#/node/Point) and returns a [region](#/node/Region). Read `m z` as *"the country that `z` belongs to"*, and `z₂ ∈ m z₁` as *"`z₁` and `z₂` are in the same country"*.

Because `Region = Set Point`, a `PlaneMap` is the same data as a binary relation on points, written curried: `m : Point → Point → Prop` in disguise. That spelling is deliberate — it is what makes `m z` usable directly as a set (you can take its [closure](#/node/regionClosure), ask whether it is [open](#/node/IsOpenRegion), intersect it with another).

Nothing is assumed. `fun _ => ∅` is a plane map. So is `fun _ => Set.univ`, and so is a relation that is wildly asymmetric. The job of the next three definitions is to cut this down:

| definition | what it adds |
|---|---|
| [PlainMap](#/node/PlainMap) | symmetry and transitivity — a *partial* equivalence relation |
| [cover](#/node/cover) | which points the map actually speaks about (`z ∈ m z`) |
| [SimpleMap](#/node/SimpleMap) | plain, plus every region open and connected |

### In one breath

Hand a plane map a dot and it hands you back the country that dot is in. It is just a lookup table; the rules about what a legal country-map looks like are written down separately.

### Where it sits

[FourColorTheorem](#/node/FourColorTheorem) quantifies over all `m : PlaneMap`. So the outermost ∀ of the whole development ranges over *every* function from points to sets of points — the hypothesis `SimpleMap m` is what narrows it. The same type carries the colourings: in [Coloring](#/node/Coloring) the second argument `k` is also a `PlaneMap`, whose regions are the colour classes. Having maps and colourings be the same kind of object is what makes [Submap](#/node/Submap) (`∀ z, m z ⊆ k z`) the right way to say *"each country gets one colour"*.
