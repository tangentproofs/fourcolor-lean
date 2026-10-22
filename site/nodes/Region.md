---
id: Region
title: "Region: any set of points whatsoever"
summary: "`Region` abbreviates `Set Point`. The type imposes nothing — not openness, not connectedness, not even nonemptiness. The docstring says so: *not required to be topologically nice*."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The word *region* is doing double duty. The **type** `Region` is just a set of points. A *region of a map* — the thing that gets coloured — is a value `m z` for a [PlaneMap](#/node/PlaneMap) `m`, and only [SimpleMap](#/node/SimpleMap) asks those to be open and connected."
  - "`Set Point` is itself `Point → Prop` in Lean, so `z ∈ r` and `r z` are the same proposition. The file uses the `∈` spelling throughout."
widgets:
  - type: region-lab
    title: "A region need not be nice: a punctured square"
    config: { region: "punctured-square", show: ["open", "closure", "connected"] }
quiz:
  - q: "Which sets of points are allowed as a `Region`?"
    type: choice
    choices: ["Only open sets", "Only connected sets", "Only bounded sets", "All of them"]
    answer: 3
    explain: "`abbrev Region := Set Point` (RealPlane.lean:37), with the docstring *A region: a set of points. Not required to be topologically nice.* Conditions are imposed later, by `IsOpenRegion`, `IsConnectedRegion` and `SimpleMap`."
  - q: "Is the empty set a `Region`, and if so is it open and connected?"
    type: choice
    choices: ["It is not a Region", "It is a Region, but neither open nor connected", "It is a Region, open but not connected", "It is a Region, and it is both open and connected"]
    answer: 3
    explain: "`isOpenRegion_empty` and `isConnectedRegion_empty` (Finitize.lean:95 and :100) prove both, each vacuously: `IsOpenRegion` quantifies over points of the region, and `IsConnectedRegion` needs `(u ∩ r).Nonempty`. This matters because a plain map sends every uncovered point to `∅`."
  - q: "`regionClosure r` has type …?"
    type: choice
    choices: ["`Region`", "`Prop`", "`Point`", "`Set Region`"]
    answer: 0
    explain: "`def regionClosure (r : Region) : Region` (RealPlane.lean:68). Closure takes a region to a region; `IsOpenRegion` and `IsConnectedRegion`, by contrast, take a region to a `Prop`."
  - q: "True or false: being a `Region` guarantees the set is nonempty."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False, and the proof relies on that. For a [PlainMap](#/node/PlainMap) `m`, any point `z` outside `cover m` has `m z = ∅` — checked in Lean against this build: `z ∉ cover m → m z = ∅` follows from `symm` and `trans` alone."
---

## Plain English

```lean
/-- A region: a set of points.  Not required to be topologically nice. -/
abbrev Region := Set Point
```

A **region** is a set of [points](#/node/Point). That is the whole definition. A region may be

- empty, or the entire plane;
- a disc, a square, a line, a single point, a Cantor set, the rationals-squared;
- open, closed, neither, or both.

In Lean, `Set Point` unfolds to `Point → Prop`, a predicate on points. So `z ∈ r` and `r z` are literally the same thing, and `r₁ ⊆ r₂` means `∀ z, z ∈ r₁ → z ∈ r₂`.

### In one breath

A region is any patch of the plane you can describe — a blob, a dot, the whole sheet, or nothing at all. The rules about what a *country* on a map looks like come later.

### Where it sits

`Region` is the output type of [PlaneMap](#/node/PlaneMap): a map sends each point `z` to a region `m z`, intended as "the country `z` lives in". The real content of the statement is in the conditions placed on those particular regions:

- [IsOpenRegion](#/node/IsOpenRegion) — every point has a rectangle neighbourhood inside;
- [IsConnectedRegion](#/node/IsConnectedRegion) — two open sets that cover it must meet;
- [regionClosure](#/node/regionClosure) — the region plus its boundary, from which [border](#/node/border), [cornerMap](#/node/cornerMap), [notCorner](#/node/notCorner) and [Adjacent](#/node/Adjacent) are built.

[SimpleMap](#/node/SimpleMap) is where the first two get required of every `m z`. Keeping the *type* unconstrained is what lets the development talk about the degenerate cases honestly: an uncovered point of a plain map has `m z = ∅`, and `∅` has to be a legal region for that to typecheck.
