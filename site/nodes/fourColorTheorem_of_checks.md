---
id: fourColorTheorem_of_checks
title: "The theorem, granted the eight computations"
summary: "The four colour theorem follows from `Reducibility` (all 633 configurations are reducible) together with one `ExcludedArity` theorem for each hub arity from 5 to 11."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "This theorem is pure mathematics: its proof is three lines and uses no computation. The computations are its *hypotheses*. The split is deliberate — `Main.lean` is checkable in minutes, `Complete.lean` is not."
  - "The `Finite D` instance in `ExcludedArity` and `RedpartSound` ranges over `Type` (universe 0), not `Type*`. `Hypermap.MinimalCounterExample` is stated in a universe variable `v`, but the hypothesis `unavoidability` that gets built here is instantiated at `Type`. Nothing in the chain needs more."
  - "`#print axioms fourColorTheorem_of_checks` was re-run on this box and gives exactly `[propext, Classical.choice, Quot.sound]`. The axioms of `fourColorTheorem` itself are upstream's claim; see the caveats on [fourColorTheorem](#/node/fourColorTheorem)."
widgets:
  - type: outline
    title: "Eight inputs in, one theorem out"
    config:
      steps:
        - text: "hred : Reducibility — every one of the 633 configurations in theConfigs is C-reducible"
          link: Reducibility
          note: "Discharged in Complete.lean by `reducible_all`; upstream's cost table puts the reducibility side at 349 modules and 3.5 core-hours of kernel work."
          hard: true
        - text: "redpartSound_theRedpart hred : RedpartSound theRedpart"
          note: "RedpartSound.lean. Converts reducibility of the database into: a part that `theRedpart` accepts fits no dart of a minimal counter-example. This is the hypothesis every presentation script carries."
        - text: "e5 … e11 : ExcludedArity (RedpartSound theRedpart) n, for n = 5,6,7,8,9,10,11"
          link: ExcludedArity
          note: "Discharged by Present5.lean … Present11.lean — 405 generated modules (406 with the hand-written `Present.lean`, which is upstream's cost-table figure), 3.9 core-hours."
          hard: true
        - text: "Hypermap.not_minimalCounterExample: no hypermap is a minimal counter-example"
          link: Hypermap.not_minimalCounterExample
          note: "Takes the soundness fact and the seven exclusions and closes the discharge argument."
        - text: "fourColorTheorem_of_unavoidability: and therefore FourColorTheorem"
          link: fourColorTheorem_of
          note: "FourColorTheorem.lean, one line: `fourColorTheorem_of unavoidability discretize`."
quiz:
  - q: "How many hypotheses does `fourColorTheorem_of_checks` take?"
    type: number
    answer: 8
    explain: "`(hred : Reducibility)` plus `e5 … e11`, seven `ExcludedArity (RedpartSound theRedpart) n` hypotheses for n = 5 … 11. Main.lean, lines 15-29."
  - q: "Why are the arities 5 through 11 exactly the ones that need excluding?"
    type: choice
    choices:
      - "they are the arities a planar map can have"
      - "below 5 is impossible because a minimal counter-example is pentagonal; above 11 is impossible because at most 5 discharge rules fire at any dart"
      - "they were chosen arbitrarily by the Coq authors"
      - "they are the arities for which reducible configurations exist"
    answer: 1
    explain: "In [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample): `hlo : 5 ≤ G.arity x := hmin.pentagonal x` and `hhi : G.arity x < 12 := G.dscore_cap1 (dscore1_le_five hred hmin) hx (by norm_num)`. With the bound 5 from [dscore1_le_five](#/node/Hypermap.dscore1_le_five), `dscore_cap1` needs `59 < (10 - 5) * d`, i.e. `d ≥ 12`."
  - q: "`ExcludedArity (RedpartSound theRedpart) 5` is an implication. What is on its left?"
    type: choice
    choices:
      - "that the hypermap is planar"
      - "`RedpartSound theRedpart` — the soundness of the reducibility test"
      - "that 633 configurations exist"
      - "nothing; it is not an implication"
    answer: 1
    explain: "`def ExcludedArity (Red : Prop) (n : ℕ) : Prop := Red → ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.arity x ≠ n` (Present.lean, line 69). The presentation scripts are proved *relative* to the reducibility test being sound, so they can be checked before reducibility is."
  - q: "True or false: the proof of `fourColorTheorem_of_checks` itself runs a kernel computation."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False. Its body is `fourColorTheorem_of_unavoidability fun H => Hypermap.not_minimalCounterExample (G := H) (redpartSound_theRedpart hred) e5 e6 e7 e8 e9 e10 e11` — three lines of term application. Every computation lives in the modules that discharge its hypotheses."
  - q: "Which single lemma turns `hred : Reducibility` into something the presentation scripts can use?"
    type: text
    answer: ["redpartSound_theRedpart", "redpartSound theRedpart", "FourColor.redpartSound_theRedpart"]
    explain: "`redpartSound_theRedpart (hred : Reducibility) : RedpartSound theRedpart`, in RedpartSound.lean. It goes through `cfReducible_of_mem`, `not_fit_theQuizTree` and `not_embed_reducible`."
---

## Plain English

This is the seam of the whole development. Above it: mathematics. Below it: eight computations.

```lean
theorem fourColorTheorem_of_checks (hred : Reducibility)
    (e5 : ExcludedArity (RedpartSound theRedpart) 5)
    ...
    (e11 : ExcludedArity (RedpartSound theRedpart) 11) :
    FourColorTheorem :=
  fourColorTheorem_of_unavoidability fun H =>
    Hypermap.not_minimalCounterExample (G := H) (redpartSound_theRedpart hred)
      e5 e6 e7 e8 e9 e10 e11
```

Line by line:

- `hred : Reducibility` — see [Reducibility](#/node/Reducibility). It says: for every index `i` with `0 ≤ i < theConfigs.length`, the configuration `theConfigs[i]!` is [CfReducible](#/node/CfReducible).
- `e5 … e11 : ExcludedArity (RedpartSound theRedpart) n` — see [ExcludedArity](#/node/ExcludedArity). Each says: *if* the reducibility test `theRedpart` is sound, then no valid hub of a counter-example has arity `n`.
- The body first turns `hred` into soundness of the test (`redpartSound_theRedpart`), hands that plus the seven exclusions to [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample) to get "no hypermap is a minimal counter-example", and feeds *that* to `fourColorTheorem_of_unavoidability`, which is one call to [fourColorTheorem_of](#/node/fourColorTheorem_of) with [discretize](#/node/discretize) supplied.

### In one breath

"Give me two facts I can only get by calculating — that 633 specific map patches can all be repaired, and that a troublesome country must have 5 to 11 sides and each of those seven cases is covered — and I will hand you the four colour theorem, with no further calculation."

### Where it sits

Directly under [fourColorTheorem](#/node/fourColorTheorem), which is literally this theorem applied to its eight inputs. `FourColor/Main.lean` is the top of the *mathematics*; `FourColor/Complete.lean` adds only the computations. That is why upstream can say "the mathematics is nearly free": 65 modules, 0.1 core-hours, against 755 modules and 7.4 core-hours of kernel evaluation below this line.
