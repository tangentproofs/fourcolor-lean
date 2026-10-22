---
id: IsOpenRegion
title: "Open, spelled out with rectangles"
summary: "`IsOpenRegion r` says every point of `r` has an open rectangle around it that stays inside `r`. `isOpenRegion_iff` proves this is exactly Mathlib's `IsOpen`, with no hypothesis on `r`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "Both halves of the existential matter: the rectangle must *contain z* and *be inside r*. Dropping the first would be satisfied by the empty box; dropping the second would be satisfied by any box at all."
  - "`isOpenRegion_iff` is an unconditional `↔` for every region. Its sibling `isConnectedRegion_iff_isPreconnected` is **not** unconditional — it takes `(hr : IsOpenRegion r)`. Do not transport that difference away."
widgets:
  - type: region-lab
    title: "Open, not open: try to fit a rectangle around an edge point"
    config: { region: "half-open-square", show: ["open", "closure"] }
quiz:
  - q: "Is the empty region open?"
    type: choice
    choices: ["Yes, vacuously", "No, there is no rectangle to exhibit", "Only in Mathlib's sense, not the elementary one"]
    answer: 0
    explain: "`IsOpenRegion r` begins `∀ z ∈ r`, and there is no such `z`. `isOpenRegion_empty` (Finitize.lean:95) is proved by `intro z hz; simp only [Set.mem_empty_iff_false] at hz`. This matters: for a plain map, every uncovered point has `m z = ∅`, and `SimpleMap.isOpen` is required at *every* point."
  - q: "Which is the correct reading of `∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r`?"
    type: choice
    choices: ["Some rectangle is contained in r", "Some rectangle contains z", "Some rectangle contains z and is contained in r", "Every rectangle containing z is contained in r"]
    answer: 2
    explain: "Both conjuncts, for the same `u` (RealPlane.lean:65). The last option is strictly stronger and would be satisfied by almost nothing."
  - q: "`isOpenRegion_iff (r : Region) : IsOpenRegion r ↔ IsOpen r`. What does it assume about `r`?"
    type: choice
    choices: ["That r is nonempty", "That r is connected", "That r is bounded", "Nothing"]
    answer: 3
    explain: "Nothing — RealPlane.lean:87 takes only `(r : Region)`. Contrast `isConnectedRegion_iff_isPreconnected` in RealPlaneMathlib.lean:37, which takes `(hr : IsOpenRegion r)`."
  - q: "Is the half-open square `{z | 0 < z.1 ∧ z.1 ≤ 1 ∧ 0 < z.2 ∧ z.2 < 1}` an open region?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No. Checked in Lean against this build: at the point `(1, 1/2)` any rectangle `u` with `1 < u.x₁` also contains points with `z.1 > 1`, which the set excludes. The `≤` in the second conjunct is what breaks it."
  - q: "Can the witnessing rectangle depend on the point `z`?"
    type: choice
    choices: ["Yes", "No, one rectangle must work for all points of r"]
    answer: 0
    explain: "Yes: the quantifiers are `∀ z ∈ r, ∃ u : Rect, …`, so `u` is chosen after `z`. A single rectangle for the whole region would force `r` to be a box."
---

## Plain English

```lean
/-- A region is open when every point of it has a rectangle neighbourhood inside
it.  This is the reference's elementary definition. -/
def IsOpenRegion (r : Region) : Prop :=
  ∀ z ∈ r, ∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r
```

Read it left to right:

1. `∀ z ∈ r` — take any point of the region.
2. `∃ u : Rect` — you must be able to produce a [rectangle](#/node/Rect) (four numbers), chosen knowing `z`.
3. `z ∈ u.toRegion` — the point is strictly inside that box, and
4. `u.toRegion ⊆ r` — the whole box is inside the region.

So: no point of an open region is on its own edge. Each one has a little breathing room — a box of positive width and height, entirely made of points of `r`.

### In one breath

A region is open if you can stand anywhere in it and still draw a tiny box around your feet without stepping outside.

### Edge cases the definition decides

| region | open? | why |
|---|---|---|
| `∅` | yes | nothing to check (`isOpenRegion_empty`, Finitize.lean:95) |
| the whole plane | yes | any box around `z` works |
| an open box `u.toRegion` | yes | `u` itself is the witness: `fun z hz => ⟨u, hz, subset_rfl⟩` |
| `{0 < x ≤ 1, 0 < y < 1}` | no | nothing fits around `(1, ½)` — verified in Lean |
| a single point | no | no box has only one point in it |

### Agreement with Mathlib

```lean
theorem isOpenRegion_iff (r : Region) : IsOpenRegion r ↔ IsOpen r
```

RealPlane.lean:87, with **no hypothesis on `r`**. Left to right: the box `u` supplied by `IsOpenRegion` is an open set by `isOpen_rect`, which gives `isOpen_iff_forall_mem_open`. Right to left: `isOpen_prod_iff` produces open `s, t` with `z ∈ s ×ˢ t ⊆ r`, and `mem_nhds_iff_exists_Ioo_subset` shrinks each of them to an interval — the four interval endpoints are exactly the four fields of the `Rect`.

The upshot: you may read the whole statement of the theorem with either definition and get the same proposition.

### Where it sits

`IsOpenRegion` is required of every region of a [SimpleMap](#/node/SimpleMap) (the `isOpen` field), and it is the only ingredient of [regionClosure](#/node/regionClosure) and [IsConnectedRegion](#/node/IsConnectedRegion) — both of which quantify over *open regions* rather than over rectangles. Via `regionClosure` it reaches [border](#/node/border), [cornerMap](#/node/cornerMap), [notCorner](#/node/notCorner) and so [Adjacent](#/node/Adjacent) and [Coloring](#/node/Coloring).
