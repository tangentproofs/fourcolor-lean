---
id: Coloring
title: "Coloring: a coarser plain map that separates neighbours"
summary: "`Coloring m k` has four fields: `k` is plain, `cover k ⊆ cover m`, `Submap m k` (each region gets one colour), and adjacent regions of `m` are never `k`-related."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "A colouring is a `PlaneMap`, not a function into a palette. Its regions *are* the colour classes, and `z₂ ∈ k z₁` means *`z₁` and `z₂` have the same colour*. Nothing names the colours; counting them is [AtMostRegions](#/node/AtMostRegions)'s job in [ColorableWith](#/node/ColorableWith)."
  - "`k` is **not** required to be a [SimpleMap](#/node/SimpleMap): colour classes are unions of far-apart countries and are normally disconnected, and nothing asks them to be open."
widgets:
  - type: map-color
    title: "Colour the four pairwise-adjacent regions"
    config: { preset: "nonvacuity", colors: 4, editable: true, show: ["adjacency", "solve"] }
quiz:
  - q: "Must the colouring `k` be a `SimpleMap`?"
    type: choice
    choices: ["Yes, open and connected", "Yes, connected only", "No, only `PlainMap k` is required"]
    answer: 2
    explain: "The first field is `plain : PlainMap k` (RealPlane.lean:171-172); there is no openness or connectedness field. A colour class is typically several disjoint countries, hence disconnected — requiring connectedness would make four colours impossible."
  - q: "The field `consistent : Submap m k` unfolds to …"
    type: choice
    choices: ["`∀ z, m z ⊆ k z`", "`∀ z, k z ⊆ m z`", "`m = k`", "`cover m ⊆ cover k`"]
    answer: 0
    explain: "`Submap m k = ∀ z, m z ⊆ k z` (RealPlane.lean:128). A whole country lands inside one colour class — the field's docstring is *Regions of `m` get a single colour*. The reverse inclusion would say each colour class is inside one country, which is the opposite of colouring."
  - q: "What do `cover_subset : cover k ⊆ cover m` and `consistent : Submap m k` give together?"
    type: choice
    choices: ["`cover k = cover m`", "`k = m`", "`cover k = ∅`", "that k has at most 4 regions"]
    answer: 0
    explain: "`cover k = cover m` — checked in Lean against this build. `cover_subset` is one inclusion; `Submap m k` gives the other, since `z ∈ m z` implies `z ∈ k z`. The colouring is defined exactly where the map is."
  - q: "In the field `adjacent : ∀ z₁ z₂, Adjacent m z₁ z₂ → z₂ ∉ k z₁`, adjacency is taken with respect to which map?"
    type: choice
    choices: ["m", "k", "both", "neither; it is a separate relation"]
    answer: 0
    explain: "`Adjacent m z₁ z₂` — the map being coloured (RealPlane.lean:178). The conclusion `z₂ ∉ k z₁` is about `k`: the two points are not the same colour. Adjacency *in k* would be meaningless, since colour classes are not regions of a map of the plane."
  - q: "Is `fun _ => Set.univ` (one colour for everything) a `Coloring` of the four-region witness map `M` of `FourColor/Nonvacuity.lean`?"
    type: choice
    choices: ["Yes", "No — it fails `cover_subset` and `adjacent`", "No — it fails `plain`", "Yes, but it is not `AtMostRegions 4`"]
    answer: 1
    explain: "It is plain and `Submap M` holds, but its cover is the whole plane, which is not inside `cover M` (the fences are uncovered), and `M` has adjacent regions, so `z₂ ∉ k z₁` fails for them. Both broken fields are exactly the ones that stop *paint everything one colour* from proving the theorem — the point made by the preamble of `Nonvacuity.lean`."
---

## Plain English

```lean
/-- `k` is a colouring of `m`: a plain map covering the same points, refined by
`m`, that separates adjacent regions. -/
structure Coloring (m k : PlaneMap) : Prop where
  /-- The colouring is a plain map. -/
  plain : PlainMap k
  /-- It covers no more than `m`. -/
  cover_subset : cover k ⊆ cover m
  /-- Regions of `m` get a single colour. -/
  consistent : Submap m k
  /-- Adjacent regions get different colours. -/
  adjacent : ∀ z₁ z₂, Adjacent m z₁ z₂ → z₂ ∉ k z₁
```

The trick is that a **colouring is a map too**. `k` is another [PlaneMap](#/node/PlaneMap); its regions are the colour classes; `z₂ ∈ k z₁` reads *"these two points have the same colour"*. No palette, no names, no `Fin 4` — just a coarser partition.

Field by field:

1. **`plain : PlainMap k`** — *same colour as* is symmetric and transitive, so the colour classes are well defined ([PlainMap](#/node/PlainMap)).
2. **`cover_subset : cover k ⊆ cover m`** — the colouring does not paint points the map leaves out, i.e. not the fences.
3. **`consistent : Submap m k`** — `∀ z, m z ⊆ k z`: every country lies inside one colour class, so a country is never split between two colours ([Submap](#/node/Submap)).
4. **`adjacent`** — if two countries are [Adjacent](#/node/Adjacent) in `m`, their points are never `k`-related: neighbours differ.

Fields 2 and 3 together pin the domain exactly: `cover k = cover m` (checked in Lean against this build). Field 3 says `k` is coarser than `m`; field 4 says it is not *too* coarse.

### In one breath

A colouring is a second, blurrier map: it rubs out some of the borders of the first one, never rubs out a border between neighbours, and never splits a country in half.

### What is deliberately absent

- **No openness, no connectedness** on `k`. A colour class is the union of all the countries sharing that colour, scattered across the plane.
- **No count.** `Coloring m k` alone allows a million colours — it is satisfied by `k = m` whenever `m` is plain. The number enters only in [ColorableWith](#/node/ColorableWith), as `AtMostRegions n k`.

That split is what makes the statement honest. `Coloring` says *what a colouring is*; `AtMostRegions` says *how few colours it uses*; neither tempts you to smuggle the bound into the definition.

### Where it sits

```lean
def ColorableWith (n : ℕ) (m : PlaneMap) : Prop := ∃ k, Coloring m k ∧ AtMostRegions n k
```

and from there straight into [FourColorTheorem](#/node/FourColorTheorem). Inside the proof, `exists_levelColoring` and `compactness_extension` (`FourColor/Finitize.lean`) build colourings of bigger and bigger finite pieces and glue them; `Nonvacuity.not_colorable` uses `plain` and `adjacent` together to run the pigeonhole that shows four colours are necessary.
