---
id: AtMostRegions
title: "AtMostRegions: n representative points hit everything"
summary: "`AtMostRegions n m` asks for a sequence `f : ℕ → Point` such that every **covered** point lies in `m (f i)` for some `i < n`. Only the first `n` values of `f` are ever used."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The name says *at most n regions*, and for a [plain map](#/node/PlainMap) that is what it delivers: `z ∈ m (f i)` forces `m z = m (f i)`, so the covered points fall into at most `n` distinct regions. For a map that is not plain the condition is looser than the name suggests — it only says the `n` sets `m (f 0), …, m (f (n-1))` cover `cover m`."
  - "Nothing requires the representatives `f i` to be distinct, to be covered, or to have distinct regions. That is exactly why the bound is *at most* and not *exactly*."
widgets:
  - type: map-color
    title: "Six regions, four colour classes: counting the classes, not the countries"
    config: { preset: "wheel5", colors: 4, show: ["solve", "adjacency"] }
quiz:
  - q: "What does `AtMostRegions 0 m` say?"
    type: choice
    choices: ["m has exactly one region", "`cover m = ∅`", "It is false for every m", "m is the empty map"]
    answer: 1
    explain: "`∃ i < 0` is unsatisfiable, so the body forces `cover m` to be empty; conversely any `f` works when there is no covered point. Checked in Lean against this build: `AtMostRegions 0 m ↔ cover m = ∅`. Note it does *not* force `m = fun _ => ∅` — only that no point lies in its own region."
  - q: "Must the representatives `f 0, …, f (n-1)` be distinct, or lie in `cover m`?"
    type: choice
    choices: ["Both", "Distinct only", "Covered only", "Neither"]
    answer: 3
    explain: "Neither. The statement is just `∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)` (RealPlane.lean:132). A duplicated or uncovered representative simply makes one of the `n` slots useless — which is what makes the bound an upper bound."
  - q: "`AtMostRegions 2 m` holds. Does `AtMostRegions 5 m`?"
    type: choice
    choices: ["Yes, with the same f", "Yes, but a new f is needed", "No", "Only for plain maps"]
    answer: 0
    explain: "The same `f`: `i < 2` implies `i < 5`. Checked in Lean against this build. The same argument gives monotonicity of [ColorableWith](#/node/ColorableWith) in the number of colours, used for example in `Nonvacuity.notColorable1`."
  - q: "Does the condition constrain uncovered points?"
    type: choice
    choices: ["Yes, they must also be hit", "No, the ∀ ranges over `cover m` only"]
    answer: 1
    explain: "`∀ z ∈ cover m` (RealPlane.lean:132). Points outside the cover are unconstrained — which is as it must be, since for a plain map their region is `∅` and nothing could hit them."
  - q: "Why does `notCorner` use `AtMostRegions 2` rather than counting points?"
    type: choice
    choices: ["Because exactly two regions always meet at a border point", "Because it counts the regions of `cornerMap m z`, i.e. the regions whose closure contains z", "Because borders are two-dimensional", "Because the colouring has at most two classes"]
    answer: 1
    explain: "`notCorner m = {z | AtMostRegions 2 (cornerMap m z)}` (RealPlane.lean:161). [cornerMap](#/node/cornerMap) `m z` deletes every region whose closure misses `z`, so counting *its* regions counts the regions meeting at `z`. The consequence drawn in the proof is `not_three_closures` (Discretize.lean:372): a non-corner point is in the closure of no three distinct regions."
---

## Plain English

```lean
/-- A map has at most `n` regions. -/
def AtMostRegions (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ f : ℕ → Point, ∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)
```

How do you say *"this map has at most `n` countries"* without having a type of countries to count? You pick **a representative point in each**, and demand that every inhabitant of the map is a compatriot of one of the first `n` representatives.

Clause by clause:

1. `∃ f : ℕ → Point` — produce an infinite list of sample points. (Infinite only for convenience; only `f 0, …, f (n-1)` are ever looked at.)
2. `∀ z ∈ cover m` — take any point the map actually [covers](#/node/cover);
3. `∃ i < n` — some index below `n`;
4. `z ∈ m (f i)` — `z` is in the same region as the `i`-th sample.

For a [plain map](#/node/PlainMap), clause 4 forces `m z = m (f i)` (`PlainMap.region_eq`), so the covered points really do fall into at most `n` regions. No sample needs to be distinct from another, and no sample needs to be covered itself — a wasted slot just means fewer than `n` regions.

### In one breath

Pick `n` pins. If every inhabited spot on the map is in the same country as one of your pins, the map has at most `n` countries.

### Edge cases the definition decides

| `n` | what it says |
|---|---|
| `0` | `cover m = ∅` — nothing is covered |
| `1` | all covered points are in one region |
| `2` | used by [notCorner](#/node/notCorner): at most two regions close up on the point |
| larger `n` | implied by smaller `n`, with the same `f` |

### Where it sits

Three uses, all load-bearing:

- **[ColorableWith](#/node/ColorableWith)** `n m` is `∃ k, Coloring m k ∧ AtMostRegions n k` — the bound is on the *colouring*, i.e. on the number of colour classes, not on the number of countries. This is where the `4` in the theorem lives.
- **[notCorner](#/node/notCorner)** uses `AtMostRegions 2 (cornerMap m z)` to say *at most two regions meet at `z`*.
- **`FiniteSimpleMap`** (RealPlane.lean:144) adds `∃ n, AtMostRegions n m` to [SimpleMap](#/node/SimpleMap), giving the finite case that the compactness argument in [fourColorTheorem_of_finite](#/node/fourColorTheorem_of_finite) reduces to.

`Nonvacuity.not_colorable` (Nonvacuity.lean:96) is the pigeonhole converse: `n+1` pairwise [adjacent](#/node/Adjacent) regions cannot satisfy `ColorableWith n`, because two of the `n+1` regions would have to land in the same one of the `n` colour classes. That is what makes `4` tight rather than decorative.
