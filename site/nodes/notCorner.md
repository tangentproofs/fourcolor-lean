---
id: notCorner
title: "notCorner: spots where at most two countries meet"
summary: "`z ∈ notCorner m` means `AtMostRegions 2 (cornerMap m z)` — among the regions whose closure contains `z`, at most two are hit. Corners, where three or more countries meet, are excluded."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The phrase *at most two regions* is exact only for a [plain map](#/node/PlainMap), where `z ∈ m (f i)` pins down the region. The literal statement is `AtMostRegions 2 (cornerMap m z)`: two representative points suffice to catch every covered point whose region closes up on `z`."
  - "`notCorner m` is a [Region](#/node/Region) — a *set of points* — not a predicate on pairs. Membership is about the spot `z`, not about any pair of countries."
widgets:
  - type: region-lab
    title: "Four quadrants: the origin is a corner, points on an axis are not"
    config: { region: "four-quadrants", show: ["corner", "closure"] }
  - type: map-color
    title: "A checkerboard: diagonal squares touch only at a corner"
    config: { preset: "checkerboard", colors: 4, show: ["corners", "adjacency"] }
quiz:
  - q: "Four open quadrant-squares meet at the origin. Is the origin in `notCorner`?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No: the origin is in the closure of all four regions, and two representatives cannot catch four pairwise-distinct regions. Checked in Lean against this build in general form — for a **plain** map, three pairwise distinct regions whose closures all contain `z` already force `z ∉ notCorner m`. The same argument is `not_three_closures` (Discretize.lean:372)."
  - q: "For the empty map `fun _ => ∅`, which points are in `notCorner`?"
    type: choice
    choices: ["None", "Only the origin", "All of them"]
    answer: 2
    explain: "All of them: `cover (cornerMap m z)` is empty, so `AtMostRegions 2` holds with any `f`. Checked in Lean against this build. `notCorner` is generous by default — it only excludes spots where three or more countries genuinely pile up."
  - q: "Does `z ∈ notCorner m` require `z` to be covered by `m`?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No. `notCorner m = {z | AtMostRegions 2 (cornerMap m z)}` (RealPlane.lean:161) puts no condition on `z` itself. The interesting non-corner points are border points, which for a plain simple map are *not* covered."
  - q: "For a plain map with open regions, is every **covered** point a non-corner?"
    type: choice
    choices: ["Yes", "No", "Only if the map is connected"]
    answer: 0
    explain: "Yes — checked in Lean against this build. If `z ∈ cover m` and `z ∈ regionClosure (m w)`, then the open region `m z` containing `z` must meet `m w`, so `m w = m z`: just one region closes up on an interior point, and one representative suffices. Corners can only happen off the countries."
  - q: "Why does the four colour theorem need corners excluded from `Adjacent`?"
    type: choice
    choices: ["To make the proof shorter", "Because otherwise a checkerboard's diagonal squares would count as neighbours, and arbitrarily many regions could be made pairwise adjacent", "Because corners are not points of the plane", "It does not; it is a convenience"]
    answer: 1
    explain: "If merely touching counted, you could run any number of wedges into a single point and make them all pairwise *adjacent*, defeating any fixed number of colours. The classical statement handles this by requiring countries to share a *boundary arc*; here the same job is done by `notCorner` inside [Adjacent](#/node/Adjacent) (RealPlane.lean:163-166)."
---

## Plain English

```lean
/-- The points lying in the closure of at most two regions. -/
def notCorner (m : PlaneMap) : Region := {z | AtMostRegions 2 (cornerMap m z)}
```

A point `z` is a **corner** of the map when three or more countries pile up on it. `notCorner m` is the set of points that are *not* corners.

The definition says it in two steps:

1. [cornerMap](#/node/cornerMap) `m z` is `m` with every region deleted whose [closure](#/node/regionClosure) misses `z` — so what is left is precisely the countries that reach `z`.
2. [AtMostRegions](#/node/AtMostRegions) `2` of that map says two representative points catch all of them: at most two countries meet at `z`.

### In one breath

Stand on a spot and count how many countries you can see arriving. If it is two or fewer, you are not on a corner.

### What falls where

| point of the plane | corner? |
|---|---|
| deep inside a country | no — only its own region reaches it (verified in Lean for plain maps with open regions) |
| in the middle of a fence between two countries | no — two regions reach it |
| where three or more countries meet | **yes** — excluded from `notCorner` |
| in open sea, far from everything | no — nothing reaches it |

The checkerboard is the picture to keep. Four open squares meeting at a single point: each diagonal pair has a nonempty [border](#/node/border), namely that one point — yet that point is a corner, so the diagonal pair is **not** [Adjacent](#/node/Adjacent). Without this clause, touching at a point would count as neighbouring, you could run arbitrarily many wedges into one spot, and no finite number of colours would do.

### The form the proof uses

```lean
theorem not_three_closures (hm : PlainMap m₀) {Nr : ℕ} {mr : Fin Nr → Point}
    (hmr : MrProper m₀ mr) {z : Point} (hz : z ∈ notCorner m₀)
    {i j l : Fin Nr} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : z ∈ regionClosure (m₀ (mr i))) (hj : z ∈ regionClosure (m₀ (mr j)))
    (hl : z ∈ regionClosure (m₀ (mr l))) : False
```

Discretize.lean:372. Three distinct region representatives, all of whose closures contain a non-corner `z`, give a contradiction: each of them must land in one of the two slots `AtMostRegions 2` provides, so two of them share a slot and hence share a region. This is what lets the discretisation step ([discretize](#/node/discretize)) assume that at most two regions border any grid edge, which is what makes the result a *map* in the combinatorial sense.

### Where it sits

`notCorner` feeds exactly one definition, [Adjacent](#/node/Adjacent):

```lean
def Adjacent (m : PlaneMap) (z₁ z₂ : Point) : Prop :=
  z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty
```

and through it, [Coloring](#/node/Coloring) and the statement itself. It is also what `Nonvacuity.adjacent_pmap` has to establish for each of the six adjacencies in the four-region witness: for each border point it checks that *only* the two intended regions have that point in their closure.
