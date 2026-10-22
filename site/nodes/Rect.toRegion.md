---
id: Rect.toRegion
title: "The open box a Rect names"
summary: "`r.toRegion` is `{z | r.x₀ < z.1 ∧ z.1 < r.x₁ ∧ r.y₀ < z.2 ∧ z.2 < r.y₁}`: all four inequalities are strict, so the edges and corners are left out."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The four conditions are a conjunction in a fixed order (left, right, bottom, top). That order is visible in the proofs, which destructure a membership proof as `⟨h1, h2, h3, h4⟩`, but it carries no mathematical content."
  - "`toRegion` is a plain `def`, not reducible. Proofs that need to see through it unfold it explicitly (`simp [Rect.toRegion]`, `rintro ⟨hw1, hw2, hw3, hw4⟩`)."
widgets:
  - type: region-lab
    title: "An open square and its closure: the edges are not in the box"
    config: { region: "open-square", show: ["open", "closure"] }
quiz:
  - q: "Is the corner point `(r.x₀, r.y₀)` a member of `r.toRegion`?"
    type: choice
    choices: ["Yes, corners are included", "No, the inequalities are strict", "Only if the rectangle is nondegenerate"]
    answer: 1
    explain: "The first conjunct is `r.x₀ < z.1`, strictly. With `z.1 = r.x₀` it fails. All four inequalities are strict (RealPlane.lean:56), which is what makes the box *open*."
  - q: "What is `(Rect.mk 1 1 0 2).toRegion`?"
    type: choice
    choices: ["A vertical segment at x = 1", "The single point (1, 1)", "The empty region", "The strip 0 < y < 2"]
    answer: 2
    explain: "Membership would need `1 < z.1 ∧ z.1 < 1`, which no real satisfies. Checked in Lean against this build: `(Rect.mk a a b c).toRegion = ∅`."
  - q: "How does `isOpen_rect` prove `IsOpen u.toRegion` in Mathlib's sense?"
    type: choice
    choices: ["By exhibiting u as a product of two open intervals", "By an ε-δ argument", "By `decide`", "By citing `isOpenRegion_iff`"]
    answer: 0
    explain: "RealPlane.lean:78-84 rewrites `u.toRegion = Set.Ioo u.x₀ u.x₁ ×ˢ Set.Ioo u.y₀ u.y₁` and applies `(isOpen_Ioo).prod isOpen_Ioo`. It is `isOpenRegion_iff` that cites `isOpen_rect`, not the other way round."
  - q: "`u.toRegion ⊆ r` appears in `IsOpenRegion`. Unfolded, what does it say?"
    type: choice
    choices: ["Every point strictly inside the box is in r", "Every point of the closed box is in r", "The box and r have the same area", "r is contained in the box"]
    answer: 0
    explain: "`⊆` on `Set Point` is `∀ z, z ∈ u.toRegion → z ∈ r`, and `z ∈ u.toRegion` is the four strict inequalities. Edge points of the box carry no obligation."
---

## Plain English

```lean
/-- The region enclosed by a rectangle. -/
def Rect.toRegion (r : Rect) : Region :=
  {z | r.x₀ < z.1 ∧ z.1 < r.x₁ ∧ r.y₀ < z.2 ∧ z.2 < r.y₁}
```

Given the four numbers of a [Rect](#/node/Rect), `toRegion` produces the actual set of [points](#/node/Point): those whose x-coordinate is strictly between the left and right edges, and whose y-coordinate is strictly between the bottom and top edges.

Line by line, `z ∈ r.toRegion` is the conjunction of four facts about the pair `z = (z.1, z.2)`:

| conjunct | reads |
|---|---|
| `r.x₀ < z.1` | `z` is to the right of the left edge |
| `z.1 < r.x₁` | `z` is to the left of the right edge |
| `r.y₀ < z.2` | `z` is above the bottom edge |
| `z.2 < r.y₁` | `z` is below the top edge |

All four are `<`, never `≤`. The box is **open**: the four edges and the four corners are outside it. Two consequences worth keeping:

- If the numbers are degenerate or inside-out (`x₁ ≤ x₀`, say), the set is empty. There is no error, just `∅`.
- Every point of the box has room around it. That is why rectangles can serve as neighbourhoods in [IsOpenRegion](#/node/IsOpenRegion), and it is why `isOpenRegion_rect` has a one-line proof: `fun z hz => ⟨u, hz, subset_rfl⟩` — the box itself is the witnessing neighbourhood of each of its points.

### In one breath

A rectangle's region is everything strictly inside the box, with the frame itself left out.

### Where it sits

This is the single primitive from which all the topology in the statement is built. [IsOpenRegion](#/node/IsOpenRegion) quantifies over rectangles; [regionClosure](#/node/regionClosure) and [IsConnectedRegion](#/node/IsConnectedRegion) quantify over the open regions that `IsOpenRegion` produces; [border](#/node/border), [cornerMap](#/node/cornerMap), [notCorner](#/node/notCorner) and [Adjacent](#/node/Adjacent) are built from closures. The bridge to the standard product topology is `isOpen_rect` (RealPlane.lean:78), which rewrites the box as `Ioo × Ioo`.
