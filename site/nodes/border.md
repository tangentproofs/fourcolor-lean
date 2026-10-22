---
id: border
title: "border: where two closures overlap"
summary: "`border m z₁ z₂` is `regionClosure (m z₁) ∩ regionClosure (m z₂)` — the points that both regions close up on. Border points usually belong to neither region."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "*Border* is suggestive but the definition is blunt: it is just the intersection of two closures. If `z₁` and `z₂` are in the same region the *border* is that region's whole closure, and if either region is empty the border is `∅`."
  - "`border m z₁ z₂` takes two **points**, not two regions. For a plain map it only depends on the two regions — `Adjacent.congr` (Finitize.lean:81) rewrites it along `PlainMap.region_eq`."
widgets:
  - type: region-lab
    title: "Two open squares sharing an edge: the edge is the border"
    config: { region: "touching-squares", show: ["border", "closure"] }
quiz:
  - q: "`z₁` and `z₂` lie in the same region of a plain map. What is `border m z₁ z₂`?"
    type: choice
    choices: ["`∅`", "the closure of that region", "that region", "a single point"]
    answer: 1
    explain: "`PlainMap.region_eq` gives `m z₁ = m z₂`, so the definition becomes `regionClosure (m z₁) ∩ regionClosure (m z₁)`. That is why [Adjacent](#/node/Adjacent) needs its *other* conjunct `z₂ ∉ m z₁`: a nonempty border on its own does not mean two distinct countries."
  - q: "Is a point of `border m z₁ z₂` necessarily covered by `m`?"
    type: choice
    choices: ["Yes, always", "No — in the intended picture it typically is not"]
    answer: 1
    explain: "No. For a simple map the regions are open and disjoint, so a point in two different closures cannot be in either region (an open region containing it would have to meet the other). Such points lie outside `cover m`; see [cover](#/node/cover) and [PlainMap](#/node/PlainMap)."
  - q: "`m z₂ = ∅`. What is `border m z₁ z₂`?"
    type: choice
    choices: ["`∅`", "`regionClosure (m z₁)`", "the whole plane", "undefined"]
    answer: 0
    explain: "`regionClosure ∅ = ∅` (checked against this build), and `r ∩ ∅ = ∅`. So an uncovered point of a plain map, whose region is empty, is never `Adjacent` to anything, even though the first conjunct `z₂ ∉ m z₁` holds vacuously."
  - q: "Is `border m z₁ z₂ = border m z₂ z₁`?"
    type: choice
    choices: ["Yes, as sets", "No", "Only for plain maps"]
    answer: 0
    explain: "Yes — it is `Set.inter_comm` (checked against this build). It is not true by `rfl`, which is why `Adjacent.symm'` (Discretize.lean:665) swaps the two components of the membership proof by hand."
---

## Plain English

```lean
/-- The common border of the regions of two points. -/
def border (m : PlaneMap) (z₁ z₂ : Point) : Region :=
  regionClosure (m z₁) ∩ regionClosure (m z₂)
```

Take the two countries `m z₁` and `m z₂`, close each of them up (add everything each one [touches](#/node/regionClosure)), and intersect. What survives is the set of points that **both countries reach**, without belonging to either.

For a [simple map](#/node/SimpleMap), where regions are open and disjoint, that is exactly the shared frontier. For the unit square `A = (0,1)×(0,1)` and the strip `B = (1,∞)×(0,1)` of `FourColor/Nonvacuity.lean`, the closures are `[0,1]×[0,1]` and `[1,∞)×[0,1]` (`clA`, `clB`), so the border is the segment `{1} × [0,1]`.

### In one breath

The border of two countries is the fence they share: the points each of them gets arbitrarily close to.

### Edge cases the definition decides

| situation | `border m z₁ z₂` |
|---|---|
| same region (`z₂ ∈ m z₁`, `m` plain) | the whole closure of that region |
| `m z₂ = ∅` (e.g. `z₂` uncovered, `m` plain) | `∅` |
| two regions touching at a single point | that one point |
| two regions far apart | `∅` |

The third row is the interesting one, and the reason [border](#/node/border) is not the end of the story. Four open quadrant-squares meeting at the origin have, for each diagonal pair, a border equal to `{(0,0)}` — nonempty, yet the pair should not count as neighbouring. That is what [notCorner](#/node/notCorner) is for.

### Where it sits

`border` feeds exactly one definition:

```lean
def Adjacent (m : PlaneMap) (z₁ z₂ : Point) : Prop :=
  z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty
```

[Adjacent](#/node/Adjacent) needs the border to contain a point that is not a [corner](#/node/notCorner). Inside the proof, `exists_adjbox` (Discretize.lean) uses `border` to extract a *rectangle straddling the frontier* of two adjacent regions, which is how an adjacency in the plane becomes an edge of the finite combinatorial map built by [discretize](#/node/discretize).
