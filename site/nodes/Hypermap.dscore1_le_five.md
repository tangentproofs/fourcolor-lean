---
id: Hypermap.dscore1_le_five
title: "At most five discharge rules fire at a dart"
summary: "In a minimal counter-example, at most five of the 71 discharge rules fit exactly at any dart — so at most five units of charge cross any edge."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The number 5 here is the bound that produces the number 11 in the arity range, via `dscore_cap1`: it needs `59 < (10 − 5)·d`, so `d ≥ 12`. If the bound were 6 instead of 5, the presentations would have to cover arities up to 14. The two numbers are not independent."
  - "The proof is a case split, not a uniform argument. For hub arities outside `[5, 8]` the set of applicable source rules is literally empty (`pickSourceDrules_eq_nil`, since every rule in `theDrules` has size in `[5, 8]`). For the four arities inside, the bound is a `decide +kernel` computation per arity. So four kernel computations sit inside this one theorem."
  - "`dscore1` is `noncomputable`: `Hypermap.arity` is `Function.minimalPeriod`, hence not computable, so `ExactFitp` is not decidable and `dcount` counts with `Classical.propDecidable`. What *is* computed is `checkDbound1`, a Boolean test on parts; `checkDbound1_le` transfers its verdict to the classical count."
  - "The theorem needs `hred : RedpartSound theRedpart`, i.e. reducibility. `checkDbound1` prunes its search using the reducibility test: branches where too many rules would fit are closed because the resulting part is accepted by `theRedpart`. So the charge bound depends on the 633 configurations."
  - "The `discharge` widget shows an *illustrative* rule (charge `6 − degree`, degree-5 faces paying each degree-≥7 neighbour), not `theDrules`. The real rules are 71 `Part` patterns describing second neighbourhoods; they are far too large to draw."
widgets:
  - type: discharge
    title: "What a discharging rule does (illustrative, not theDrules)"
    config:
      preset: random
      rule: simple
  - type: outline
    title: "The two cases"
    config:
      steps:
        - text: "Rewrite the goal at the hub two faces forward"
          note: "set x := G.invFace2 y; then y = face (face x), and dbound1_eq turns `dscore1 (face (face x))` into `dbound1 (pickSourceDrules (arity x) theDrules) x` — the number of source rules of a hub of arity `arity x` that fit at `x`."
        - text: "Case A: the hub arity is outside [5, 8] — nothing can fire"
          note: "pickSourceDrules n theDrules = [] for such n, because every rule in theDrules has size in [5,8] (size_mem_theDrules). An empty list has count 0 ≤ 5."
        - text: "Case B: arity 5, 6, 7 or 8 — the bound is computed"
          note: "interval_cases on G.arity x, then `decide +kernel` four times, via checkDbound1_le: the test checkDbound1 theRedpart (druleFork conversePart n) (Part.free n) 5 evaluates to true."
          hard: true
        - text: "Candidate counts per arity (computed on this box)"
          note: "pickSourceDrules gives 6 rules for arity 5, 14 for arity 6, 40 for arity 7, 11 for arity 8 — 71 in total. The theorem says at most five of them can fit the same dart at once."
        - text: "Consumed by: not_minimalCounterExample, to cap the arity at 11"
          link: Hypermap.not_minimalCounterExample
quiz:
  - q: "What does `G.dscore1 y` count?"
    type: choice
    choices:
      - "the number of sides of the face of `y`"
      - "the number of discharge rules in `theDrules` that fit *exactly* at `G.invFace2 y`"
      - "the net charge of the face of `y`"
      - "the number of darts in the node of `y`"
    answer: 1
    explain: "`noncomputable def dscore1 (x : D) : ℕ := dcount (G.ExactFitp (G.invFace2 x)) theDrules` (Discharge.lean, line 422). Upstream's docstring: *the charge transferred from the face of `x` to the face of `edge x`*."
  - q: "How many rules are in `theDrules`?"
    type: number
    answer: 71
    explain: "`def theDrules : List Part := symmetrizeDrules baseDrules`, where `baseDrules` has 38 entries (the 32 Robertson–Sanders–Seymour–Thomas rules with specialised variants) and `symmetrizeDrules` adds the reflection across the third spoke of each non-symmetric one. `#eval theDrules.length` gives 71 on this box."
  - q: "For which hub arities is the set of applicable source rules empty?"
    type: choice
    choices:
      - "all arities below 5"
      - "every arity outside `[5, 8]`"
      - "every arity outside `[5, 11]`"
      - "none; some rule applies at every arity"
    answer: 1
    explain: "`theorem pickSourceDrules_eq_nil {n : ℕ} (hn : ¬ (5 ≤ n ∧ n ≤ 8)) : pickSourceDrules n theDrules = []`, because `size_mem_theDrules` says every rule has `Part.size` in `[5, 8]`. So for arity 9, 10, 11 or more, *no charge leaves the hub at all* — the bound is trivially 0."
  - q: "For hub arity 7, how many candidate source rules are there, and how many can fit at once?"
    type: choice
    choices:
      - "40 candidates, at most 5 fitting"
      - "40 candidates, all 40 can fit"
      - "7 candidates, at most 5 fitting"
      - "71 candidates, at most 5 fitting"
    answer: 0
    explain: "`#eval (pickSourceDrules 7 theDrules).length` is 40 on this box (6 for arity 5, 14 for 6, 40 for 7, 11 for 8 — summing to 71). The theorem bounds the number that fit *the same dart simultaneously* by 5, and that bound is the `decide +kernel` computation."
  - q: "Why does the bound 5 matter?"
    type: choice
    choices:
      - "it is the number of colours minus one"
      - "`dscore_cap1` turns it into the arity cap: `59 < (10 − 5)·d` forces `d ≥ 12`, so a positively charged face has fewer than 12 sides"
      - "it bounds the ring size of a configuration"
      - "it is the minimum arity of a pentagonal map"
    answer: 1
    explain: "`G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num) : G.arity x < 12` in [not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample). With the bound `m`, a face of arity `d` has charge at most `60 − 10d + d·m`; positivity needs `59 < (10 − m)·d`. The seven presentations exist because `m = 5` gives `d ∈ [5, 11]`."
  - q: "Does this theorem depend on reducibility of the 633 configurations?"
    type: choice
    choices:
      - "no, it is purely about counting rules"
      - "yes: its hypothesis is `hred : RedpartSound theRedpart`, and `checkDbound1` prunes its search with that test"
      - "only for arity 5"
      - "no, it depends on Euler's formula instead"
    answer: 1
    explain: "`theorem dscore1_le_five (hred : RedpartSound theRedpart) (hmin : G.MinimalCounterExample) (y : D) : G.dscore1 y ≤ 5`. `checkDbound1_le hredp hfit …` takes the soundness fact as `hredp : ∀ y q, theRedpart q = true → ¬ G.ExactFitp y q`, which is how the search closes branches: a part in which six rules would fit is itself accepted by the reducibility test, hence fits nothing."
---

## Plain English

**Theorem.** In a minimal counter-example, no dart has more than five of the 71 discharge rules fitting it exactly. Equivalently: at most five units of charge cross any one edge in the discharging argument.

```lean
theorem dscore1_le_five (hred : RedpartSound theRedpart)
    (hmin : G.MinimalCounterExample) (y : D) : G.dscore1 y ≤ 5
```

- `hred` — the reducibility test is sound. See [Reducibility](#/node/Reducibility).
- `hmin` — `G` is a [minimal counter-example](#/node/Hypermap.MinimalCounterExample).
- `G.dscore1 y` — `dcount (G.ExactFitp (G.invFace2 y)) theDrules`, the number of rules (counted with multiplicity) that fit exactly at the dart two faces back from `y`.

### In one breath

The discharging rules say things like "if the face you are standing on has five sides, and the face to its left has seven, and the one beyond that has at least nine, then hand one unit of charge across this edge." There are 71 such rules, and in principle several could apply at the same spot, each handing over a unit. How many at once? This theorem says at most five — and that single number is what makes the whole case analysis finite: a face with twelve or more sides starts at `60 − 120 = −60` and can receive at most `5 × 12 = 60`, so it can never end up in credit. Twelve is out, thirteen is out, everything above is out. Only five to eleven survive, and those are the seven presentation scripts.

### The two cases

The proof (Unavoidability.lean, lines 21-46) splits on whether the hub arity is in `[5, 8]`.

**Outside the range: nothing fires.**

```lean
rw [pickSourceDrules_eq_nil hrange, dbound1]
simp
```

Every rule in `theDrules` has `Part.size` between 5 and 8 — a rule is a description of the second neighbourhood of a hub, and the hubs these rules are written for have five to eight sides. So for a hub of arity 9, 10, 11, …, `pickSourceDrules n theDrules` is the empty list, the count is 0, and `0 ≤ 5` holds for free.

**Inside the range: compute.**

```lean
have hfit : G.ExactFitp x (Part.free (G.arity x)) := G.exact_fitp_free hpenta x
refine checkDbound1_le hredp hfit ?_
obtain ⟨h5, h8⟩ := hrange
interval_cases h : G.arity x <;> decide +kernel
```

Four computations, one each for arity 5, 6, 7 and 8. The candidate counts, measured on this box:

| hub arity | source rules available |
|---:|---:|
| 5 | 6 |
| 6 | 14 |
| 7 | 40 |
| 8 | 11 |
| other | 0 |

For arity 7 the search has to show that no dart can simultaneously fit six of the 40 candidates. `checkDbound1` does that by a bounded recursion over the rules, and — crucially — it is allowed to close a branch by *reducibility*: if a part in which six rules would all fit is accepted by `theRedpart`, then by `hred` no dart of a minimal counter-example fits it, so that branch is impossible. This is why the charge bound needs the configuration database; the two halves of the proof are not independent even here.

### Where it sits

Used exactly once, by [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample), as the input to `Hypermap.dscore_cap1`:

```lean
have hhi : G.arity x < 12 :=
  G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num)
```

Together with pentagonality (`5 ≤ arity`, from `Birkhoff.lean`) that leaves exactly the seven arities covered by the [ExcludedArity](#/node/ExcludedArity) scripts. See [Hypermap.Planar](#/node/Hypermap.Planar) for where the `+120` total charge comes from, and [theConfigs](#/node/theConfigs) for the database the pruning appeals to.
