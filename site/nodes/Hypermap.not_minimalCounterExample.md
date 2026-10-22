---
id: Hypermap.not_minimalCounterExample
title: "Unavoidability: no minimal counter-example"
summary: "Given soundness of the reducibility test and the seven excluded arities, no finite hypermap is a minimal counter-example: a positively charged face would have 5 to 11 sides, and each case is ruled out."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "Eight hypotheses, all conditional on the same `RedpartSound theRedpart`. The theorem is therefore relative until [Reducibility](#/node/Reducibility) is discharged. Upstream's file comment: *The scripts themselves are hypotheses here, so that the collation is checked independently of the computations that discharge them.*"
  - "`[Finite D]` with `D : Type` — universe 0 only, matching `ExcludedArity` and the `unavoidability` hypothesis of [fourColorTheorem_of](#/node/fourColorTheorem_of)."
  - "The charge argument is *not* re-derived here. `Hypermap.posz_dscore` (some face is positively charged) and `Hypermap.dscore_cap1` (a uniform bound on per-dart transfer bounds the arity of a charged face) live in `Discharge.lean`; `posz_dscore` rests on `sum_dscore_transversal`, which is Euler's formula for planar plain cubic connected maps in disguise."
  - "Only this theorem and `dscore1_le_five` constitute `Unavoidability.lean` — 79 lines. The 405 generated `Present*` modules sit under its seven hypotheses."
widgets:
  - type: walkthrough
    title: "Step through the proof (Unavoidability.lean, lines 48-75)"
    config:
      steps:
        - text: "Assume G is a minimal counter-example, and collect its derived geometry"
          lean: |-
            intro hmin
            have hgeo : G.PlanarPlainCubicConnected :=
              ⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩
          note: "plain and planar are fields of MinimalCounterExample.base; cubic and connected are theorems about it (cubic by two Walkup transforms, connected because a smaller component would itself be a counter-example)."
          link: Hypermap.MinimalCounterExample
          uses: [Hypermap.MinimalCounterExample, Hypermap.Planar]
        - text: "Euler's formula: some face is positively charged"
          lean: |-
            obtain ⟨x, hx⟩ := G.posz_dscore hgeo
          note: "dscore x = 60 - 10 * arity x + (sum of the net transfers around the face). For a planar plain cubic connected map the total over a face transversal is exactly 120 (sum_dscore_transversal, from 6 * (face count) = (dart count) + 12), so not every face can be non-positive."
          uses: [Hypermap.dscore, Hypermap.Planar]
          hard: true
        - text: "So x is a valid hub"
          lean: |-
            have hvalid : ValidHub G x := ⟨hmin, hmin.pentagonal, hx⟩
          note: "ValidHub bundles minimality, pentagonality and positive charge. hmin.pentagonal comes from Birkhoff.lean."
          link: ExcludedArity
        - text: "Lower bound: at least five sides"
          lean: |-
            have hlo : 5 ≤ G.arity x := hmin.pentagonal x
          note: "Pentagonal is `∀ x, 4 < G.arity x`. Faces of arity 2, 3 or 4 give reducible rings — that is the content of Birkhoff.lean."
          hard: true
        - text: "Upper bound: fewer than twelve sides"
          lean: |-
            have hhi : G.arity x < 12 :=
              G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num)
          note: "dscore_cap1 needs 59 < (10 - m) * d with m = 5, i.e. 59 < 5d, i.e. d ≥ 12. The 5 is exactly dscore1_le_five: at most five discharge rules fire at any dart."
          link: Hypermap.dscore1_le_five
          uses: [Hypermap.dscore1_le_five, Hypermap.dscore_cap1]
          hard: true
        - text: "Seven cases, seven presentations"
          lean: |-
            interval_cases h : G.arity x
            · exact e5 hred G x hvalid h
            · exact e6 hred G x hvalid h
            · exact e7 hred G x hvalid h
            · exact e8 hred G x hvalid h
            · exact e9 hred G x hvalid h
            · exact e10 hred G x hvalid h
            · exact e11 hred G x hvalid h
          note: "Each eN is `ExcludedArity (RedpartSound theRedpart) N`, i.e. a function from the soundness fact and a valid hub of arity N to False."
          link: ExcludedArity
          uses: [ExcludedArity]
  - type: discharge
    title: "Charges moving around a pentagonal map (illustrative rule)"
    config:
      preset: pentakis
      rule: simple
quiz:
  - q: "How many hypotheses does `not_minimalCounterExample` take?"
    type: number
    answer: 8
    explain: "`hred : RedpartSound theRedpart` plus `e5 … e11`, seven `ExcludedArity (RedpartSound theRedpart) n`. Unavoidability.lean, lines 48-58. Note all eight mention the same `RedpartSound theRedpart`."
  - q: "Where does the lower bound `5 ≤ G.arity x` come from?"
    type: choice
    choices:
      - "`hmin.pentagonal`, i.e. `MinimalCounterExample.pentagonal` from `Birkhoff.lean`"
      - "`dscore_cap1`"
      - "it is assumed"
      - "`Hypermap.posz_dscore`"
    answer: 0
    explain: "`have hlo : 5 ≤ G.arity x := hmin.pentagonal x`, with `def Pentagonal : Prop := ∀ x : D, 4 < G.arity x`. The proof that a minimal counter-example is pentagonal is `Birkhoff.lean`'s main theorem: small rings (arity 2, 3, 4) are reducible."
  - q: "Where does the upper bound `G.arity x < 12` come from?"
    type: choice
    choices:
      - "the fact that no configuration has ring size above 14"
      - "`dscore_cap1` applied with the bound 5 from `dscore1_le_five`: `59 < (10 − 5)·d` forces `d ≥ 12`"
      - "the number of discharge rules, 71"
      - "`hmin.pentagonal`"
    answer: 1
    explain: "`G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num)` with `d := 12`. The signature is `dscore_cap1 {m : ℕ} (hm : ∀ y, G.dscore1 y ≤ m) (hx : 0 < G.dscore x) {d : ℕ} (hd : 59 < (10 - (m : ℤ)) * d) : G.arity x < d`; with `m = 5` the smallest `d` satisfying `59 < 5d` is 12."
  - q: "Which theorem supplies 'some face is positively charged'?"
    type: choice
    choices:
      - "`Hypermap.dscore_cface`"
      - "`Hypermap.posz_dscore`, for a `PlanarPlainCubicConnected` hypermap"
      - "`Hypermap.evenGenus`"
      - "`Hypermap.FourColorable.bridgeless`"
    answer: 1
    explain: "`theorem posz_dscore (hG : G.PlanarPlainCubicConnected) : ∃ x : D, 0 < G.dscore x` (Discharge.lean, line 565). It is proved by contradiction from `sum_dscore_transversal`, which says the total charge over a face transversal is 120 — Euler's formula for planar plain cubic connected maps, via `cubic_Euler : 6 * cycleCount G.face = Nat.card D + 12`."
  - q: "What are the four geometric properties collected as `PlanarPlainCubicConnected`, and which two are *theorems* rather than fields of `MinimalCounterExample`?"
    type: choice
    choices:
      - "planar, plain, cubic, connected; `cubic` and `connected` are theorems"
      - "planar, plain, cubic, connected; `planar` and `plain` are theorems"
      - "planar, bridgeless, plain, precubic; all four are fields"
      - "plain, cubic, pentagonal, connected; `pentagonal` is a theorem"
    answer: 0
    explain: "`⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩`. `plain` and `planar` are projections of `base : PlanarBridgelessPlainPrecubic`; `MinimalCounterExample.cubic` (Coloring.lean:449) and `.connected` (Patch.lean:1687) are theorems (the structure only assumes *pre*cubic)."
  - q: "True or false: this theorem performs a kernel computation."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False. `not_minimalCounterExample` is 28 lines of ordinary tactics: collect the geometry, two bounds, `interval_cases`, seven applications. Its companion in the same file, [dscore1_le_five](#/node/Hypermap.dscore1_le_five), *does* contain `decide +kernel` — four small computations, one per hub arity in `[5, 8]`."
---

## Plain English

**Theorem.** No hypermap is a minimal counter-example — granted that the reducibility test is sound, and that each of the seven hub arities 5 through 11 is excluded by its presentation.

```lean
theorem not_minimalCounterExample (hred : RedpartSound theRedpart)
    (e5 : ExcludedArity (RedpartSound theRedpart) 5)
    ...
    (e11 : ExcludedArity (RedpartSound theRedpart) 11) :
    ¬ G.MinimalCounterExample
```

The proof is six moves:

1. Assume `hmin : G.MinimalCounterExample`. Harvest its geometry: planar and plain from `base`, and *cubic* and *connected* as theorems (the structure only demands [precubic](#/node/Hypermap.MinimalCounterExample)).
2. `Hypermap.posz_dscore` gives a dart `x` whose face has positive charge.
3. Package `x` as a `ValidHub`: minimal counter-example, pentagonal, positively charged.
4. Lower bound: `5 ≤ G.arity x`, because a minimal counter-example is pentagonal.
5. Upper bound: `G.arity x < 12`, because at most five discharge rules fire at any dart ([dscore1_le_five](#/node/Hypermap.dscore1_le_five)) and `dscore_cap1` turns that into an arity cap.
6. `interval_cases` on `G.arity x` — exactly seven values — and each is closed by its `ExcludedArity` hypothesis.

### In one breath

Give each country a bank balance: `60 − 10 × (number of sides)`. Pentagons start with `+10`, hexagons with `0`, heptagons with `−10`, and so on. Euler's formula says the balances add up to exactly `+120` across the whole map, so *somebody is in the black*. Now let countries make small payments to each other according to a fixed list of 71 local rules; the total is unchanged, so somebody is still in the black. How many sides can a country in the black have? At least five, because a minimal counter-example has no squares or triangles. At most eleven, because the net flow across each of its sides can bring it at most 5 units, so a country with `d` sides ends up at most `60 − 10d + 5d = 60 − 5d`, which is non-positive once `d ≥ 12`. Seven possibilities left — and for each one, a separate mechanical case analysis says it cannot happen. So nobody is in the black. But somebody must be. Contradiction.

### The charge, precisely

```lean
noncomputable def dscore1 (x : D) : ℕ := dcount (G.ExactFitp (G.invFace2 x)) theDrules
noncomputable def dscore2 (x : D) : ℤ := (G.dscore1 (G.edge x) : ℤ) - G.dscore1 x
noncomputable def dscore (x : D) : ℤ :=
  60 - 10 * (G.arity x : ℤ) + ((orbitList G.face x).map G.dscore2).sum
```

- `dscore1 x` counts how many of the 71 rules in `theDrules` fit *exactly* at the dart two faces back from `x` (`invFace2`). That is the charge leaving the face of `x` across the edge at `x`.
- `dscore2 x` is the *net* flow into the face of `x` across that edge.
- `dscore x` is the initial charge `60 − 10·arity` (that is `10 · (6 − sides)`) plus the net flows around the whole face.

`Hypermap.dscore_cface` says the charge depends only on the face, not the dart. `Hypermap.sum_dscore_transversal` says the total over a transversal of the faces is 120, which is `cubic_Euler` (`6 · faces = darts + 12`) rearranged. Hence `posz_dscore`.

The rules themselves: `baseDrules` has 38 entries (Robertson–Sanders–Seymour–Thomas's 32 rules, with some specialised variants), and `theDrules = symmetrizeDrules baseDrules` has **71**, adding the reflection across the third spoke of every rule that is not already symmetric. (Both counts checked by `#eval` on this box.)

### Where it sits

This is the whole of the combinatorial half's conclusion. Consumed once, by [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks), which wraps it as the `unavoidability` argument of [fourColorTheorem_of](#/node/fourColorTheorem_of). Under it: [Hypermap.dscore1_le_five](#/node/Hypermap.dscore1_le_five), the seven [ExcludedArity](#/node/ExcludedArity) scripts, and through `hred` the entire reducibility side — [Reducibility](#/node/Reducibility), [CfReducible](#/node/CfReducible), [theConfigs](#/node/theConfigs).
