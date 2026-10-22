---
id: Point
title: "Point: an ordered pair of real numbers"
summary: "`Point` is an abbreviation for Mathlib's `ℝ × ℝ`. The theorem is stated about the real coordinate plane, with no extra structure bolted on."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`abbrev` makes `Point` *reducible*: Lean unfolds it to `ℝ × ℝ` whenever it wants to. There is no separate `Point` type to keep apart from a pair of reals, and `#print Point` shows `@[reducible] def FourColor.Point : Type := ℝ × ℝ`."
  - "Calling this the Euclidean plane is slightly generous. The statement never mentions a distance. Every topological notion it uses is spelled out with open rectangles (`Rect`), so only the order and the arithmetic of `ℝ` are involved. Mathlib's product topology on `ℝ × ℝ` shows up only in the agreement lemmas (`isOpenRegion_iff`, `regionClosure_eq`, `isConnectedRegion_iff_isPreconnected`)."
widgets:
  - type: outline
    title: "Where Point sits in the statement"
    config:
      steps:
        - text: "`Point = ℝ × ℝ` — a pair of real coordinates."
          link: "#/node/Point"
        - text: "`Region = Set Point` — any set of points at all."
          link: "#/node/Region"
        - text: "`PlaneMap = Point → Region` — a region for every point."
          link: "#/node/PlaneMap"
        - text: "`SimpleMap m` — plain, open, connected."
          link: "#/node/SimpleMap"
        - text: "`ColorableWith 4 m` — a four-class colouring exists."
          link: "#/node/ColorableWith"
        - text: "`FourColorTheorem` — the first implies the second, for every `m`."
          link: "#/node/FourColorTheorem"
          hard: true
quiz:
  - q: "What is `Point` definitionally?"
    type: choice
    choices: ["A pair of real numbers", "An abstract type with axioms for incidence", "A complex number", "A point of an arbitrary metric space"]
    answer: 0
    explain: "`abbrev Point := ℝ × ℝ` (RealPlane.lean:34). `#print Point` confirms it unfolds to `ℝ × ℝ`."
  - q: "How many real numbers does a single `Point` consist of?"
    type: number
    answer: 2
    explain: "One for each factor of `ℝ × ℝ`. They are written `z.1` and `z.2`; `Rect.toRegion` constrains exactly those two (RealPlane.lean:56)."
  - q: "True or false: the statement of the theorem uses a distance function on `Point`."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False. `IsOpenRegion` is defined with open rectangles (`∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r`), and `regionClosure` and `IsConnectedRegion` are defined from `IsOpenRegion`. No metric, no ε, anywhere in RealPlane.lean."
  - q: "The Coq reference spends 2,284 lines on the real numbers (axiomatising a complete ordered field, proving categoricity, building Dedekind cuts). Why does this Lean file spend none?"
    type: choice
    choices: ["It works over the rationals instead", "It assumes the four colour theorem for ℝ and derives the rest", "It uses Mathlib's `ℝ`, where the axiomatisation and the categoricity theorem already exist", "It avoids real numbers entirely"]
    answer: 2
    explain: "The module docstring (RealPlane.lean:11-19): Coq's core logic has no quotient types, so reals had to be a setoid of denotations; in Lean `ℝ` is Mathlib's, `ConditionallyCompleteLinearOrderedField` is the axiomatisation and `LinearOrderedField.inducedOrderRingIso` is the categoricity theorem."
---

## Plain English

```lean
/-- A point of the real plane. -/
abbrev Point := ℝ × ℝ
```

One line. A **point** is an ordered pair `(x, y)` of real numbers. `ℝ` is Mathlib's real numbers — the completion you learned about, not a floating-point approximation and not a computable subset.

`abbrev` rather than `def` means the abbreviation is *reducible*: anywhere Lean needs to, it silently replaces `Point` by `ℝ × ℝ`. So `z : Point` is literally a pair, and you write its coordinates as `z.1` and `z.2`. You will see exactly that in [Rect.toRegion](#/node/Rect.toRegion).

### In one breath

A point is a dot on graph paper: two numbers, an across and an up.

### Where it sits

`Point` is the bottom of the vocabulary stack that the statement of the theorem is built from:

| built from `Point` | what it is |
|---|---|
| [Region](#/node/Region) | `Set Point` — any collection of points |
| [PlaneMap](#/node/PlaneMap) | `Point → Region` — a region attached to every point |
| [Rect](#/node/Rect) | four reals naming an open box of points |

Everything else in [RealPlane.lean](https://github.com/corun1024/4ct/blob/3db71e0/FourColor/RealPlane.lean) — [IsOpenRegion](#/node/IsOpenRegion), [regionClosure](#/node/regionClosure), [IsConnectedRegion](#/node/IsConnectedRegion), [SimpleMap](#/node/SimpleMap), [Adjacent](#/node/Adjacent), [Coloring](#/node/Coloring) — is assembled from those three.

What matters for trust is what `Point` *doesn't* bring with it. It brings no topology, no metric, no notion of a curve or a boundary. The file imports three Mathlib topology modules, but only to prove afterwards that its hand-rolled definitions agree with Mathlib's. Read the statement with the hand-rolled definitions and you need nothing beyond `<` on `ℝ`.
