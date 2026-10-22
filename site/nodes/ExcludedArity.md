---
id: ExcludedArity
title: "ExcludedArity: a hub arity is ruled out"
summary: "`ExcludedArity Red n` says: granted `Red`, no valid hub of a counter-example has arity `n` — one such theorem for each of the seven arities 5 to 11."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`ExcludedArity` is *relative*: it is an implication whose antecedent `Red` is the soundness of a reducibility test. `exclude5 … exclude11` are proved with `Red := RedpartSound theRedpart` and are therefore conditional theorems until [Reducibility](#/node/Reducibility) is discharged. That split is deliberate — the presentation scripts can be checked before the certificates exist."
  - "`Red` is an arbitrary `Prop` in the definition. Nothing in `ExcludedArity` ties it to reducibility; the tie is made by `succeed_by_reducibility` and `succeed_by_hubcap`, which take a `RedpartSound redp` argument."
  - "`ValidHub G x` carries three fields: `mce : G.MinimalCounterExample`, `pentagonal : G.Pentagonal`, and `pos : 0 < G.dscore x`. Upstream's comment says pentagonality travels with the hub because Coq imported it from `birkhoff.v`; `Birkhoff.lean` is now ported, so `MinimalCounterExample.pentagonal` makes the second field derivable from the first — and `Unavoidability.lean` builds the hub as `⟨hmin, hmin.pentagonal, hx⟩`."
  - "Built on this box: `exclude5`, `exclude6`, `exclude9`, `exclude10` and `exclude11` (149 modules); `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each. `exclude7` and `exclude8` were not built here (one `Present7` check module peaks at 9.2 GB, `Present8` at 6.4 GB, beyond what this shared 15 GB machine could spare); for those two, upstream's build is the evidence."
  - "The seven scripts are mechanical translations of Coq's `present5.v` … `present11.v` (CeCILL-B); their headers say so. They are 405 generated Lean modules totalling about half a million lines, and every side condition in them is a `decide +kernel` computation. None of them was built on this box, except that the coordinator reports some of Present5/6/9/10/11 building; the numbers quoted here come from the source and from upstream's cost table."
  - "The `discharge` widget below uses an *illustrative* rule (charge `6 − degree`, degree-5 faces sending 1/5 to each degree-≥7 neighbour). It is **not** `theDrules`, which has 71 entries and transfers one unit per matching second-neighbourhood pattern."
widgets:
  - type: discharge
    title: "Discharging, illustratively: who ends up in credit"
    config:
      preset: icosahedron
      rule: simple
  - type: outline
    title: "The four steps a presentation script may take"
    config:
      steps:
        - text: "Start: exclude_arity n (h : Red → SucceedsIn (Part.free n) (Part.free n))"
          note: "Part.free n is the completely unconstrained part of n subparts; exact_fitp_free says every dart of arity n in a pentagonal map fits it. So the whole case analysis begins from `nothing is known about the neighbourhood`."
        - text: "Split (succeed_by_split): refine the goal into two complementary arity ranges"
          note: "Pcase in the Coq scripts. Splitting at one SubpartLoc of one subpart at a bound k gives two subgoals; the second may use the first as an extra hypothesis. The side condition `Part.GoodSplit i j k p` is decidable, and is discharged by `decide +kernel`."
        - text: "Similarity (succeed_by_similarity): close a goal by a case already settled"
          note: "Up to a rotation by j subparts and optionally a reflection (`p.mirror`, with ValidHub.mirror and MinimalCounterExample.mirror doing the work). Three decidable side conditions."
          link: Hypermap.MinimalCounterExample
        - text: "Reducibility (succeed_by_reducibility): the part is accepted by the test"
          note: "`redp p = true` plus RedpartSound redp. This is where Red is used, and where the 633 configurations enter."
          link: Reducibility
          hard: true
        - text: "Hubcap (succeed_by_hubcap): the charge bounds alone close the goal"
          note: "A Hubcap is a list of constraints `one j b` / `two j₁ j₂ b` on the net transfers around the hub. If they cover every edge of the hub and sum to at most its initial charge, no positively charged dart fits the part. The 339 `…Chk…` modules are these checks."
          hard: true
quiz:
  - q: "`ExcludedArity Red n` unfolds to what?"
    type: choice
    choices:
      - "`∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.arity x ≠ n`"
      - "`Red → ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.arity x ≠ n`"
      - "`Red → ∀ G, ¬ G.MinimalCounterExample`"
      - "`Red ∧ ∀ G x, G.arity x ≠ n`"
    answer: 1
    explain: "Present.lean, lines 69-71. It is an implication with `Red` on the left; `exclude5 … exclude11` instantiate `Red := RedpartSound theRedpart`, so they only become unconditional once [Reducibility](#/node/Reducibility) is proved."
  - q: "`ValidHub G x` requires which three things?"
    type: choice
    choices:
      - "`G.Planar`, `G.Cubic`, `G.arity x = 5`"
      - "`G.MinimalCounterExample`, `G.Pentagonal`, `0 < G.dscore x`"
      - "`G.MinimalCounterExample`, `G.Connected`, `G.arity x ≤ 11`"
      - "`G.Plain`, `G.Cubic`, `G.Bridgeless`"
    answer: 1
    explain: "`structure ValidHub {D : Type} [Finite D] (G : Hypermap D) (x : D) : Prop where mce : G.MinimalCounterExample; pentagonal : G.Pentagonal; pos : 0 < G.dscore x` (Present.lean, lines 42-55)."
  - q: "`exclude_arity n` requires a proof of what?"
    type: choice
    choices:
      - "`Red → SucceedsIn (Part.free n) (Part.free n)`"
      - "`Successful (Part.free n)`"
      - "`Red → ∀ G x, G.arity x = n`"
      - "`Part.free n = Part.nil`"
    answer: 0
    explain: "`theorem exclude_arity {Red : Prop} (n : ℕ) (h : Red → SucceedsIn (Part.free n) (Part.free n)) : ExcludedArity Red n`. The proof feeds in the trivial `ForcedPart` (`fun _ _ _ hfit => hfit`) and uses `exact_fitp_free hx.pentagonal x` to show the hub does fit the free part."
  - q: "`SucceedsIn p₀ p` means what?"
    type: choice
    choices:
      - "`Successful p₀ → Successful p`"
      - "`ForcedPart p₀ p → Successful p`"
      - "`Successful p ∧ ForcedPart p₀ p`"
      - "`p.cmp p₀ = .subset`"
    answer: 1
    explain: "`def SucceedsIn (p₀ p : Part) : Prop := ForcedPart p₀ p → Successful p`, where `ForcedPart p₀ p` says every valid hub fitting `p₀` also fits `p`, and `Successful p` says no valid hub fits `p` exactly. The `p₀` slot carries the accumulated context of the case analysis."
  - q: "Which of the four script steps is the one that uses reducibility of the 633 configurations?"
    type: choice
    choices: ["split", "similarity", "reducibility (`succeed_by_reducibility`)", "none of them"]
    answer: 2
    explain: "`theorem succeed_by_reducibility {redp : Part → Bool} (hred : RedpartSound redp) {p₀ p : Part} (h : redp p = true) : SucceedsIn p₀ p`. The hubcap step also takes a `RedpartSound` argument, because `hubcapFit` calls the test on refined parts — so two of the four steps consume it."
  - q: "A `Part` describes what, exactly?"
    type: choice
    choices:
      - "a configuration map"
      - "the second neighbourhood of a dart of a plain cubic hypermap, as an arity range for each face in it"
      - "a Kempe chain"
      - "a list of 633 indices"
    answer: 1
    explain: "`Part.lean`: *A part describes the second neighbourhood of a dart `x` of a plain cubic hypermap by giving a range of arities for each face that occurs in it,* grouped into subparts (spoke, hat, fans) listed counterclockwise around the hub. `Hypermap.Fitp x p` checks each range against the actual arity; `ExactFitp x p := G.arity x = p.size ∧ G.Fitp x p` adds that the hub arity is the part's length."
---

## Plain English

```lean
/-- Assuming `Red`, no hub of a counter-example has arity `n`. -/
def ExcludedArity (Red : Prop) (n : ℕ) : Prop :=
  Red → ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.arity x ≠ n
```

Line by line:

- `Red` is a placeholder for "the reducibility test is sound". In practice it is always `RedpartSound theRedpart`.
- `ValidHub G x` means: `G` is a [minimal counter-example](#/node/Hypermap.MinimalCounterExample), every face of it has at least five sides, and the face of the dart `x` has **positive charge** after discharging (`0 < G.dscore x`).
- `G.arity x ≠ n` — `arity` is `Function.minimalPeriod G.face x`, the number of darts in the face of `x`, i.e. how many sides that country has.

So: *granted that the reducibility test is sound, the positively charged face of a minimal counter-example cannot have exactly `n` sides.* Seven of these, for `n = 5, 6, 7, 8, 9, 10, 11`, plus the two bounds `5 ≤ arity` and `arity < 12`, give a contradiction — see [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample).

### In one breath

After the charge-passing, somebody in the map is in credit. Whoever it is has between five and eleven sides. So go through those seven cases, and in each case interrogate the neighbourhood of that country: how many sides does the country to its left have? And the one beyond that? Each answer splits the case in two, and the tree of answers is walked until every branch dies — either because the local picture now matches one of the 633 reducible patches (so the map was colourable after all), or because the charge bookkeeping around that country already adds up to a contradiction, or because the branch is a rotation or reflection of a branch already closed. `ExcludedArity … n` is the claim that the tree for `n` sides is fully closed.

### What a presentation script looks like

The vocabulary is four lemmas in `Present.lean`, and a script is nothing but a nested application of them. `Present11.lean` in full:

```lean
theorem exclude11 : ExcludedArity (RedpartSound theRedpart) 11 := by
  apply exclude_arity
  intro hred
  refine succeed_by_split .spoke 0 7 false (by decide +kernel) ?_ ?_
  · exact s11_step318 hred
  intro L0_1
  exact s11_step316 hred L0_1
```

One split at the top, and its two branches are 2,199 lines of generated lemmas in `Present11Step1.lean` plus six `…Chk…` modules of hubcap checks. `Present8.lean` is similar but uses `succeed_by_similarity` at the top level:

```lean
  refine succeed_by_split .spoke 7 5 true (by decide +kernel) ?_ ?_
  · exact s8_step5504 hred
  intro L0_1
  refine succeed_by_split .spoke 0 5 true (by decide +kernel) ?_ ?_
  · exact succeed_by_similarity 1 false L0_1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro _
  exact s8_step115 hred L0_1
```

Across the seven arities: 405 generated modules — 339 `…Chk…` hubcap-check modules, 37 `…Step…` modules, 15 `…Hub…` modules, seven `…Defs…` modules and the seven top-level scripts; with the hand-written `Present.lean` that is the 406 of upstream's cost table. Arity 7 is the worst, with 129 modules; arity 5 needs only four. Upstream's cost table puts the whole lot at 3.9 core-hours of kernel time.

### Why the memory budget shows up in the statement

Upstream's README explains why the scripts are split so finely:

> every hubcap check is a kernel computation, and the kernel retains every term a computation allocates until the declaration ends. A check of a few thousand search steps costs gigabytes. So large hubcaps are split into finer case analyses before emission — a hubcap valid on a part stays valid on a refinement of it — each check is its own declaration, and `Elab.async` is switched off in generated modules so declarations run one at a time and memory is released between them.

That is why there are 339 `Chk` modules rather than seven.

### Where it sits

Seven `ExcludedArity` hypotheses are seven of the eight arguments of [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks); the eighth is [Reducibility](#/node/Reducibility), which supplies the `Red` they all assume. They are consumed by [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample), which pairs them with the arity bounds. For where the number 11 comes from, see [Hypermap.dscore1_le_five](#/node/Hypermap.dscore1_le_five).
