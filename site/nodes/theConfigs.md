---
id: theConfigs
title: "theConfigs: the 633 reducible configurations"
summary: "A list of 633 `Config` records — a symmetry flag, a contract (edge indices), and a construction program — mechanically translated from Coq's `configurations.v`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`theConfigs` is **data**, not a theorem. It asserts nothing. The claim that each entry is reducible is [Reducibility](#/node/Reducibility), discharged by 349 generated certificate modules; the claim that every minimal counter-example contains one of them is the seven [ExcludedArity](#/node/ExcludedArity) presentations."
  - "The file header says the configurations were translated *mechanically* from `configurations.v` of the Coq development (CeCILL-B). The data is Gonthier and Werner's, which is Robertson–Sanders–Seymour–Thomas's. Upstream's LICENSE records this; no Coq source text is copied, but the data is a translation and must keep that credit."
  - "Configuration numbering is off by one from the list index: upstream's docstring says *configuration number `n` has index `n - 1`*, so `cf001` is `theConfigs[0]`."
  - "`theorem length_theConfigs : theConfigs.length = 633 := rfl` works in `Configurations.lean` only with `set_option maxRecDepth 8000`. In `Complete.lean` the same fact is re-proved as `theConfigs_length … := by decide +kernel`, because `rfl` there would unfold the whole literal list. The two are different proofs of the same statement, in different modules, for memory reasons."
  - "The counts in this page (633 entries, 63 with `sym = true`, contracts of 1 to 4 darts, ring sizes 6 to 14, programs up to 46 steps) were computed on this box by `#eval` against the built `FourColor.Main`. They describe the data, not the mathematics."
widgets:
  - type: reducible
    title: "The Birkhoff diamond: the smallest reducible configuration"
    config:
      config: birkhoff-diamond
  - type: trace-bits
    title: "Traces of a ring of 6, packed as one number"
    config:
      n: 6
quiz:
  - q: "How many entries does `theConfigs` have?"
    type: number
    answer: 633
    explain: "`theorem length_theConfigs : theConfigs.length = 633 := rfl` (Configurations.lean, line 3187), and again as `theConfigs_length` in `Complete.lean` by `decide +kernel`. Checked by `#eval` here too."
  - q: "A `Config` has three fields. Which are they?"
    type: choice
    choices:
      - "`sym : Bool`, `contract : List ℕ`, `prog : CProg`"
      - "`ring : List ℕ`, `kernel : List ℕ`, `colors : List Color`"
      - "`hypermap : Hypermap D`, `ring : List D`, `contract : List D`"
      - "`arity : ℕ`, `sym : Bool`, `prog : CProg`"
    answer: 0
    explain: "`structure Config where sym : Bool; contract : List ℕ; prog : CProg` (CfMap.lean, line 331). `sym` says the configuration is symmetric so its reflection need not be checked; `contract` gives the contract edges as indices into the construction process; `prog` is the construction program. The hypermap itself is *derived*: `cfmap cf := cpmap cf.prog`."
  - q: "What is `cf001`?"
    type: choice
    choices:
      - "`⟨true, [13], [.H, .R 3, .H, .R 5, .H, .R 5, .Y, .R 4, .H, .R 4, .Y, .R 2, .Y, .R 1, .Y]⟩`"
      - "`⟨false, [], []⟩`"
      - "the Birkhoff diamond, with ring size 6"
      - "a hypermap with 13 darts"
    answer: 0
    explain: "Configurations.lean, lines 17-18. Symmetric, a one-edge contract at index 13, and a 15-step program. (`cf000 : Config := ⟨false, [0], [.H]⟩` is a dummy `Inhabited` default so that `cfs[i]!` is total.)"
  - q: "Which `CpStep` constructors may appear in a configuration program?"
    type: choice
    choices:
      - "all of `R`, `R'`, `Y`, `H`, `U`, `K`, `A`"
      - "`R n`, `Y` and `H` only, and the program must end in `Y`"
      - "`Y` and `H` only"
      - "`R n` and `U` only"
    answer: 1
    explain: "`def CpStep.IsConfig : CpStep → Prop | .R _ => True | .Y => True | .H => True | _ => False` and `def ConfigProg (cp : CProg) : Prop := (∀ s ∈ cp, s.IsConfig) ∧ cp.getLast? = some .Y` (CfMap.lean, lines 281-299). The program is interpreted right to left, so ending in `Y` means it *starts* from a `Y` step."
  - q: "What is the `sym` flag for?"
    type: choice
    choices:
      - "it says the configuration is its own dual"
      - "it says the configuration equals its reflection, so when scanning for the pattern the mirror image need not be checked separately"
      - "it says the contract is symmetric"
      - "it marks the configurations that are D-reducible rather than C-reducible"
    answer: 1
    explain: "Upstream's field docstring: *Whether the configuration is symmetric, so that its reflection need not be checked when scanning for reducible patterns.* 63 of the 633 have `sym = true` (checked by `#eval`). When it is false, the search also tries `G.mirror` — which is why `MinimalCounterExample.mirror` exists; see `fit_theQuizTree`."
  - q: "At most how many darts does a configuration's contract have?"
    type: number
    answer: 4
    explain: "`ValidContract.size_le : cc.length ≤ 4` (Coloring.lean), and `#eval` over `theConfigs` gives a maximum `contract` length of 4 (minimum 1, matching `ValidContract.one_le_size`). A contract of exactly four darts additionally needs a *triad* in the kernel of the ring."
---

## Plain English

This is the database. 633 small patches of map, each of which — if it ever showed up inside a minimal counter-example — could be used to fix a colouring. The proof's job is to show that *some* patch from this list always shows up.

```lean
/-- Configuration 1. -/
def cf001 : Config :=
  ⟨true, [13], [.H, .R 3, .H, .R 5, .H, .R 5, .Y, .R 4, .H, .R 4, .Y, .R 2, .Y, .R 1, .Y]⟩
...
/-- The construction programs of the reducible configurations;
configuration number `n` has index `n - 1`. -/
def theConfigs : List Config := [cf001, cf002, …, cf633]
```

A `Config` (from `CfMap.lean`) is three pieces of data:

```lean
structure Config where
  sym : Bool          -- the configuration equals its mirror image
  contract : List ℕ   -- the contract edges, as indices into the construction
  prog : CProg        -- the construction program
```

- `prog : CProg = List CpStep` is a tiny stack program. Reading right to left from a single edge, each step grows the map: `Y` adds a Y-junction and a new face, `H` adds an H-junction and closes an inner face, `R n` rotates the start point `n` steps around the outer ring. A *configuration* program uses only those three and must end in `.Y`. `cfmap cf := cpmap cf.prog` interprets it as a pointed hypermap, and `cfring cf := (cfmap cf).cpring.reverse` is the ring of darts around its boundary.
- `contract : List ℕ` names the edges to be erased when the configuration is contracted — `cfcontract` turns these indices into actual darts. Between one and four of them; four requires an extra *triad* condition.
- `sym : Bool` is a search optimisation, not mathematics: if false, the pattern scanner also looks for the mirror image.

### In one breath

Each of the 633 entries is a recipe for drawing a small blob of countries, written as a sequence of about fifteen to forty-six moves ("add a triangle here, spin round, add another"). Along with the recipe comes a short list of edges to pinch shut. That's it — no proofs, no pictures, no hypermap written out. The hypermap is computed from the recipe when needed, and the whole point of storing recipes rather than maps is that a recipe is a few dozen bytes while the map it builds is not.

### What the data looks like

Measured on this box, by `#eval` against the built `FourColor.Main`:

| | |
|---|---|
| entries | 633 |
| `sym = true` | 63 (they sit mostly among the low-numbered entries; why is a guess on my part, not something the Lean says) |
| contract size | 1 to 4 darts |
| ring size (`cprsize cf.prog`) | 6 to 14 |
| program length | 15 to 46 steps |

Ring size 6 to 14 is the familiar range from the Robertson–Sanders–Seymour–Thomas unavoidable set (literature, not Lean). The smallest and most famous member, the **Birkhoff diamond** (ring 6, four interior faces), is the widget above.

### Where it sits

Three consumers:

1. [Reducibility](#/node/Reducibility) — `ReducibleInRange 0 theConfigs.length theConfigs`, i.e. every entry is [CfReducible](#/node/CfReducible). This is the hypothesis `hred` of [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks), discharged by 349 generated modules.
2. `theQuizTree` / `theRedpart` — a decision tree computed from the configurations, which given a part (a description of a dart's second neighbourhood) answers whether every map matching that part must contain one of the 633 kernels. `fit_theQuizTree` is the link: if the tree fits at a dart of a plain cubic map, some configuration's kernel is embedded there, possibly after mirroring.
3. `Complete.lean`'s `theConfigs_length`, needed to match `reducible_all : ReducibleInRange 0 633 theConfigs` against the definition.

The two facts the proof needs about this list are of very different character: *everything on it is reducible* is 3.5 core-hours of kernel computation; *something on it always appears* is 3.9 core-hours in the presentation scripts. Neither is mathematics in the ordinary sense, and both are checked by the Lean kernel rather than trusted.
