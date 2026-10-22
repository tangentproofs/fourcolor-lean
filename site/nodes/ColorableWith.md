---
id: ColorableWith
title: "ColorableWith: some colouring uses at most n colours"
summary: "`ColorableWith n m` is `∃ k, Coloring m k ∧ AtMostRegions n k` — there exists a colouring of `m` whose colour classes are caught by at most `n` representative points."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "It is an existential. It asserts that *a* colouring exists; it does not produce one, does not say it is unique, and says nothing about any other colouring of the same map."
  - "`n` bounds the colour classes of `k` — the regions of the colouring — not the regions of `m`. A map with a thousand countries can be `ColorableWith 4`."
widgets:
  - type: map-color
    title: "Four regions that need four colours"
    config: { preset: "nonvacuity", colors: 4, editable: true, show: ["solve", "adjacency"] }
  - type: map-color
    title: "Four regions that need only two: the checkerboard"
    config: { preset: "checkerboard", colors: 4, editable: true, show: ["solve", "corners"] }
quiz:
  - q: "Is `ColorableWith` an existential or a universal statement about `k`?"
    type: choice
    choices: ["Existential: some k works", "Universal: every k works", "Neither; k is fixed"]
    answer: 0
    explain: "`∃ k, Coloring m k ∧ AtMostRegions n k` (RealPlane.lean:182). As with any ∃, nothing is claimed about other candidates, and no construction is handed back."
  - q: "`ColorableWith 3 m` holds. Does `ColorableWith 4 m`?"
    type: choice
    choices: ["Yes, with the same k", "Yes, but k must be changed", "No", "Only if m is finite"]
    answer: 0
    explain: "Yes, the same `k`: `AtMostRegions` is monotone in `n` (same representative sequence, `i < 3` implies `i < 4`). Checked in Lean against this build. `Nonvacuity.notColorable1` runs the same step in reverse to get from *not 3-colourable* to *not 1-colourable*."
  - q: "`n` in `ColorableWith n m` bounds the number of …"
    type: choice
    choices: ["regions of m", "colour classes of k", "border points", "adjacent pairs"]
    answer: 1
    explain: "`AtMostRegions n k` — the second argument is `k`, the colouring (RealPlane.lean:182). The number of regions of `m` is unbounded, and that is the whole interest of the theorem."
  - q: "Does `ColorableWith` require the colouring to be open or connected?"
    type: choice
    choices: ["Both", "Open only", "Neither"]
    answer: 2
    explain: "Neither: the only conditions on `k` are the four fields of [Coloring](#/node/Coloring), and none is topological. Colour classes are normally disconnected unions of countries."
  - q: "`Nonvacuity.notColorable3 : ¬ ColorableWith 3 M`. What is the argument?"
    type: choice
    choices: ["A computer search over colourings", "Pigeonhole: four pairwise adjacent regions, three colour representatives", "The Jordan curve theorem", "Induction on the number of regions"]
    answer: 1
    explain: "`not_colorable` (Nonvacuity.lean:96) takes `n+1` pairwise adjacent points, maps each to the index of its colour via `AtMostRegions n k`, and applies `Fintype.exists_ne_map_eq_of_card_lt`: two of them share a colour class, contradicting `Coloring.adjacent`. (That file is not built on this box; this is read from its source.)"
---

## Plain English

```lean
/-- A map is colourable with `n` colours. -/
def ColorableWith (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ k, Coloring m k ∧ AtMostRegions n k
```

Two parts, both already defined:

- `Coloring m k` — `k` is a legitimate [colouring](#/node/Coloring) of `m`: a plain map on the same covered points, coarser than `m`, separating [adjacent](#/node/Adjacent) countries;
- `AtMostRegions n k` — the colouring itself has [at most `n` regions](#/node/AtMostRegions), i.e. at most `n` colour classes.

So *"four-colourable"* means: there is a way of grouping the countries into at most four classes so that no two neighbours end up in the same class. The classes are not labelled; `AtMostRegions 4 k` produces four representative points `f 0, f 1, f 2, f 3` and asks that every painted point share its colour with one of them.

### In one breath

You can repaint the map with at most `n` colours so that no two neighbouring countries match.

### Properties

| fact | why |
|---|---|
| monotone in `n`: `ColorableWith a m → a ≤ b → ColorableWith b m` | same `k`, same representative sequence (checked in Lean against this build) |
| says nothing about a *minimum* number of colours | it is an upper bound; lower bounds come from pigeonhole arguments like `Nonvacuity.not_colorable` |
| not a construction | the `∃` is a proposition; the proof is classical (`Classical.choice` is among the axioms) |

### Where it sits

This is the conclusion of the theorem:

```lean
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m
```

and of its finite cousin `FourColorTheoremFinite`, which assumes `FiniteSimpleMap m` instead. The bridge between them is the compactness argument in [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite).

That `4` cannot be lowered: `FourColor/Nonvacuity.lean` builds a simple map `M` out of four open connected regions of the plane that are pairwise [adjacent](#/node/Adjacent), and proves `¬ ColorableWith 3 M`. It then instantiates the theorem at that very map (`applies : ColorableWith 4 M`), so the statement demonstrably says something about a map that genuinely needs four colours.
