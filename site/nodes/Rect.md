---
id: Rect
title: "Rect: four numbers naming an open box"
summary: "A `Rect` is a structure with four real fields `x₀ x₁ y₀ y₁`. Nothing requires `x₀ < x₁` or `y₀ < y₁`, so a `Rect` is allowed to name an empty box."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`Rect` is the *name* of a box, not the box. The set of points is [Rect.toRegion](#/node/Rect.toRegion). A `CoeFun` instance (RealPlane.lean:58) lets you write `u z` for `z ∈ u.toRegion`, which is the only place the two get conflated."
  - "Because the fields are unconstrained, `Rect` is really a four-tuple of reals. Degenerate and inside-out boxes are legal values and simply denote `∅`; checked in Lean against this build: `(Rect.mk a a b c).toRegion = ∅`."
widgets:
  - type: region-lab
    title: "An open square, and the rectangles that fit inside it"
    config: { region: "open-square", show: ["open"] }
quiz:
  - q: "How many fields does the structure `Rect` have?"
    type: number
    answer: 4
    explain: "`x₀`, `x₁`, `y₀`, `y₁`, all of type `ℝ` (RealPlane.lean:44-52), documented as left, right, bottom and top edge."
  - q: "Does the structure require `x₀ < x₁`?"
    type: choice
    choices: ["Yes, it is a field of the structure", "Yes, it is enforced by the type of `x₁`", "No, there is no such condition"]
    answer: 2
    explain: "No. The structure is four bare reals. `Rect.mk 1 1 0 2` is a perfectly good `Rect`; checked against this build, its `toRegion` is `∅`, because `toRegion` demands `1 < z.1 ∧ z.1 < 1`."
  - q: "What is `Rect` used for in the statement of the theorem?"
    type: choice
    choices: ["To tile the plane into countries", "To give an elementary definition of *open*", "To bound the number of regions", "To define adjacency"]
    answer: 1
    explain: "`IsOpenRegion r := ∀ z ∈ r, ∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r` (RealPlane.lean:64-65). Rectangles are the basic neighbourhoods, which is how the file states openness without importing a topology."
  - q: "With the `CoeFun` instance in place, what does `u z` mean for `u : Rect` and `z : Point`?"
    type: choice
    choices: ["`z ∈ u.toRegion`", "the x-coordinate of `u` at `z`", "`u.toRegion ⊆ {z}`", "it is a type error"]
    answer: 0
    explain: "`instance : CoeFun Rect (fun _ => Point → Prop) := ⟨fun r z => z ∈ r.toRegion⟩` (RealPlane.lean:58)."
---

## Plain English

```lean
/-- An open rectangle. -/
structure Rect where
  /-- Left edge. -/   x₀ : ℝ
  /-- Right edge. -/  x₁ : ℝ
  /-- Bottom edge. -/ y₀ : ℝ
  /-- Top edge. -/    y₁ : ℝ
```

A `Rect` records four numbers: a left edge, a right edge, a bottom edge and a top edge. That is all it is — the four coordinates, bundled.

Note what is *absent*. There is no field saying `x₀ < x₁`, and none saying `y₀ < y₁`. So `Rect.mk 5 2 0 1` is a legal value. It just denotes the empty set of points once you pass it through [Rect.toRegion](#/node/Rect.toRegion), which asks for `5 < z.1 ∧ z.1 < 2`. Leaving the condition off keeps the structure trivial to build: anywhere the proof needs a box around a point it writes `⟨a, b, c, d⟩` and proves the inequalities it actually needs, instead of carrying them around.

### In one breath

A `Rect` is the four numbers you would type into a drawing program to place a box: left, right, bottom, top. Nobody stops you from typing them in the wrong order.

### Where it sits

Rectangles are the *basic neighbourhoods* of this development. Mathlib would define open sets via the topology on `ℝ × ℝ`; [RealPlane.lean](https://github.com/corun1024/4ct/blob/3db71e0/FourColor/RealPlane.lean) instead defines

- [IsOpenRegion](#/node/IsOpenRegion) directly from rectangles, and then
- [regionClosure](#/node/regionClosure) and [IsConnectedRegion](#/node/IsConnectedRegion) from `IsOpenRegion`.

So a reader who wants to check *what the theorem says* only has to understand `<` on `ℝ` and this four-field record. The bridge to Mathlib is `isOpen_rect : IsOpen u.toRegion` (RealPlane.lean:78), proved by rewriting `u.toRegion` as `Set.Ioo u.x₀ u.x₁ ×ˢ Set.Ioo u.y₀ u.y₁` — a product of two open intervals.

Rectangles come back later in the proof as the grid of the discretisation step ([discretize](#/node/discretize) and the `SRect`/`SMatte` machinery), where a map of the plane is approximated by a finite union of scaled boxes.
