---
id: Hypermap.Planar
title: "Planar: genus zero"
summary: "`G.Planar` is defined as `G.genus = 0` — the Euler-formula condition. The Jordan-curve characterisation is a theorem, in one direction only."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`Planar` is *not* defined as an embedding in the plane, nor as the Jordan condition. It is arithmetic: `G.genus = 0`. The link to the Jordan curve property is the separate theorem `Hypermap.Planar.jordan [Finite D] (h : G.Planar) : G.Jordan` in `Jordan.lean`."
  - "Only the direction `Planar → Jordan` is proved. `Jordan → Planar` (Coq's `Jordan_planar`, with `Jordan_WalkupE`) is deliberately not ported, because nothing in the development uses it. So the two conditions are *not* shown equivalent here."
  - "`Planar` is stated for arbitrary `D : Type*`, and `genus` on an infinite dart type is junk (`Nat.card D = 0`). Every geometric use carries `[Finite D]`."
  - "Reading `Planar` as the Euler identity `EulerLhs = EulerRhs` is only legitimate via `Hypermap.evenGenus`; see the caveats on [Hypermap.genus](#/node/Hypermap.genus) about truncated `ℕ` subtraction."
  - "Planarity alone does not make a hypermap colourable. `discretize` delivers `PlanarBridgeless`, and the four-colour argument additionally needs plain + precubic, obtained via the cube construction."
widgets:
  - type: hypermap
    title: "A genus-one hypermap: two loops at one node, so not planar"
    config:
      preset: torus
      show: [cycles, euler, planar]
  - type: hypermap
    title: "Two faces on a square: still planar"
    config:
      preset: square-2faces
      show: [cycles, euler, planar, connected]
quiz:
  - q: "How is `Hypermap.Planar` defined?"
    type: choice
    choices:
      - "`∃ f : D → ℝ × ℝ, …` an embedding into the plane"
      - "`G.genus = 0`"
      - "`G.Jordan`"
      - "`G.EulerLhs = G.EulerRhs`"
    answer: 1
    explain: "`def Planar : Prop := G.genus = 0` (Hypermap.lean, lines 306-307). One line, no topology. The Jordan condition is a different definition in the same file, and `EulerLhs = EulerRhs` follows only with `evenGenus`."
  - q: "Which implication between `Planar` and `Jordan` is proved in this development?"
    type: choice
    choices:
      - "both directions"
      - "`Planar → Jordan` only"
      - "`Jordan → Planar` only"
      - "neither"
    answer: 1
    explain: "`theorem Planar.jordan [Finite D] (h : G.Planar) : G.Jordan` (Jordan.lean, line 643). Upstream's README: *Two results are deliberately not ported, because nothing uses them: `Jordan_planar` and `Jordan_WalkupE`, the converse direction of the planarity–Jordan equivalence.*"
  - q: "`G.PlanarBridgeless` bundles `Planar` with what?"
    type: choice
    choices:
      - "`G.Plain`"
      - "`G.Bridgeless`, i.e. `∀ x, ¬ G.CFace x (G.edge x)`"
      - "`G.Connected`"
      - "`G.Cubic`"
    answer: 1
    explain: "`structure PlanarBridgeless : Prop where planar : G.Planar; bridgeless : G.Bridgeless` (Geometry.lean, line 1311), and `def Bridgeless : Prop := ∀ x : D, ¬ G.CFace x (G.edge x)` — no face contains both ends of an edge."
  - q: "Is the one-dart hypermap (all three permutations the identity, on `Unit`) planar?"
    type: choice
    choices: ["yes", "no"]
    answer: 0
    explain: "Yes. `EulerLhs = 2·1 + 1 = 3`, `EulerRhs = 1 + 1 + 1 = 3`, so `genus = 0`. (Checked in Lean against these definitions.) It is nevertheless *not* bridgeless — `CFace x (edge x)` holds since `edge x = x` — and not four-colourable, which is consistent: `FourColorable.bridgeless` says a colourable map is bridgeless."
  - q: "Why is planarity expressed arithmetically rather than topologically?"
    type: choice
    choices:
      - "because Lean cannot talk about the plane"
      - "because it turns planarity into a finite, decidable condition on orbit counts, so the whole combinatorial half of the proof stays finite"
      - "because the Jordan curve theorem is false in Lean"
      - "because genus is easier to compute than an embedding"
    answer: 1
    explain: "This is Gonthier's central design decision. The topology is confined to [discretize](#/node/discretize); below it, `Planar` is an equation between natural numbers, and the Jordan curve property needed by the configuration machinery is derived combinatorially by `Planar.jordan`."
---

## Plain English

```lean
/-- The Euler-formula planarity condition. -/
def Planar : Prop := G.genus = 0
```

That is the whole definition. A hypermap is planar when its [genus](#/node/Hypermap.genus) is zero — when the count

> `2·(components) + (darts) = (edges) + (vertices) + (faces)`

comes out exactly, with no shortfall. For a connected ordinary map that is `V − E + F = 2`.

### In one breath

"Flat" is a counting condition, not a drawing condition. Count the arrows, the edges, the corners and the countries of your map; if the numbers balance the way they do on a sphere, the map is planar. No picture, no coordinates, no topology — just arithmetic that a computer can check. Everything in the combinatorial half of the four colour proof uses planarity only through this equation and its consequences.

### What planarity is used *for*

Two things.

**Euler counting.** For a planar plain cubic connected hypermap, `Hypermap.cubic_Euler` gives `6 * cycleCount G.face = Nat.card D + 12`. That is the source of the number 120 in the discharging argument: the total charge `∑ (60 − 10·arity)` over the faces works out to exactly 120, so some face is positively charged (`Hypermap.posz_dscore`). See [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample).

**The Jordan curve property.** A ring of darts in a planar map separates the map into an inside and an outside. Combinatorially this is `Hypermap.Jordan`: no *Moebius path* exists. The implication

```lean
theorem Planar.jordan [Finite D] (h : G.Planar) : G.Jordan
```

is proved in `Jordan.lean` by a long induction on darts through the Walkup transforms (`walkupE`, `walkupN`, `walkupF`). It is what licenses `Patch.lean`, `Sew.lean` and `Snip.lean` — cutting a map along a ring, gluing two maps along a common border, and talking about "the disk a ring delimits" — which is the machinery the 633 configurations are embedded with.

The converse, `Jordan → Planar`, is one of the two results upstream chose not to port. So in this development the two notions are related by one arrow, not an equivalence. Nothing is lost: every use goes `planar → Jordan`.

### Where it sits

`Planar` is `usedBy` 119 declarations. The ones on the spine:

- [discretize](#/node/discretize) produces a `PlanarBridgeless` hypermap.
- [Hypermap.MinimalCounterExample](#/node/Hypermap.MinimalCounterExample) requires `PlanarBridgelessPlainPrecubic`, which contains it.
- [fourColorTheorem_of](#/node/fourColorTheorem_of) consumes `PlanarBridgeless` and strengthens it via the cube construction, which preserves genus (`planar_cube`).

See [Hypermap](#/node/Hypermap) for the three permutations and [Hypermap.genus](#/node/Hypermap.genus) for the formula being set to zero.
