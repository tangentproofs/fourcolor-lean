---
id: cornerMap
title: "cornerMap: keep only the regions whose closure touches z"
summary: "`cornerMap m z` is the map `m` with every region deleted whose closure misses `z`. Counting *its* regions is how [notCorner](#/node/notCorner) counts how many countries meet at `z`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`cornerMap m z` is itself a [PlaneMap](#/node/PlaneMap), not a number and not a set of regions. The counting is done afterwards by [AtMostRegions](#/node/AtMostRegions) — reusing the region-counting machinery is the whole trick of the definition."
  - "The point `z` is a parameter, not a point of the map. It is typically *not* in `cover m` — it is a border point."
widgets:
  - type: region-lab
    title: "Four quadrants meeting at the origin: whose closure contains it?"
    config: { region: "four-quadrants", show: ["corner", "closure"] }
quiz:
  - q: "`z ∉ regionClosure (m z₁)`. What is `cornerMap m z z₁`?"
    type: choice
    choices: ["`m z₁`", "`∅`", "`{z}`", "`{z₁}`"]
    answer: 1
    explain: "The second conjunct of `{z₂ | z₂ ∈ m z₁ ∧ z ∈ regionClosure (m z₁)}` fails for every `z₂`, so the set is empty. Checked in Lean against this build."
  - q: "`z ∈ regionClosure (m z₁)`. What is `cornerMap m z z₁`?"
    type: choice
    choices: ["`m z₁`", "`∅`", "`regionClosure (m z₁)`", "`{z} ∪ m z₁`"]
    answer: 0
    explain: "The second conjunct is then true outright, so the set collapses to `{z₂ | z₂ ∈ m z₁}` = `m z₁`. Checked in Lean against this build. So `cornerMap m z` keeps the touching regions intact and empties all the others."
  - q: "What is `cover (cornerMap m z)`?"
    type: choice
    choices: ["`cover m`", "`{w | w ∈ cover m ∧ z ∈ regionClosure (m w)}`", "`regionClosure (m z)`", "`{z}`"]
    answer: 1
    explain: "By definition `cover m' = {w | w ∈ m' w}`, and unfolding `cornerMap` gives exactly the stated set — checked against this build, where the equation holds by `rfl`. This is the set that `AtMostRegions 2` then has to cover with two representatives."
  - q: "Must `z` itself be covered by `m` for `cornerMap m z` to make sense?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No; `z` is just a parameter of the definition (RealPlane.lean:157). In the intended use — [notCorner](#/node/notCorner) and [Adjacent](#/node/Adjacent) — `z` is a border point, which for a plain simple map is *not* covered."
  - q: "If `m` is a `PlainMap`, is `cornerMap m z` one too?"
    type: choice
    choices: ["Yes", "No", "Only when z is covered"]
    answer: 0
    explain: "Yes — checked in Lean against this build. Symmetry and transitivity follow from those of `m` plus `PlainMap.region_eq`, since the side condition `z ∈ regionClosure (m z₁)` depends only on the region."
---

## Plain English

```lean
/-- The map of regions whose closure contains a given point. -/
def cornerMap (m : PlaneMap) (z : Point) : PlaneMap :=
  fun z₁ => {z₂ | z₂ ∈ m z₁ ∧ z ∈ regionClosure (m z₁)}
```

Fix a point `z` — think of it as a spot on the fence. `cornerMap m z` is a new [plane map](#/node/PlaneMap), built from `m` by a filter:

- if the region `m z₁` [closes up on](#/node/regionClosure) `z`, keep it unchanged;
- otherwise, replace it by `∅`.

Both halves are checked in Lean against this build. So `cornerMap m z` is *`m` restricted to the countries that touch `z`*. Its covered set is

```
cover (cornerMap m z) = {w | w ∈ cover m ∧ z ∈ regionClosure (m w)}
```

— and that equation holds by `rfl`.

### In one breath

Stand on a spot. `cornerMap` is the map you get by erasing every country that doesn't reach where you're standing.

### Why build a whole map just to count

Because the counting machinery already exists. There is no type of regions in this development, so [AtMostRegions](#/node/AtMostRegions) counts a map's regions by asking for `n` representative points that catch every covered point. Filtering `m` down to the touching regions and then applying `AtMostRegions 2` says *at most two countries meet at `z`* without ever having to form a set of regions. That is precisely [notCorner](#/node/notCorner):

```lean
def notCorner (m : PlaneMap) : Region := {z | AtMostRegions 2 (cornerMap m z)}
```

### Where it sits

`cornerMap` feeds exactly one definition, [notCorner](#/node/notCorner), which feeds exactly one, [Adjacent](#/node/Adjacent) — the definition that decides which pairs of countries must get different colours. (Both are also named by proofs: `notCorner_pmap`, `not_three_closures`, `exists_adjbox`.) The consequence the proof actually consumes is `not_three_closures` (Discretize.lean:372): *a non-corner point cannot lie in the closure of three distinct regions*, proved by pigeonholing the three regions into the two slots that `AtMostRegions 2 (cornerMap m z)` provides. Checked in Lean against this build: for a plain map, three pairwise-distinct regions whose closures all contain `z` do force `z ∉ notCorner m`.
