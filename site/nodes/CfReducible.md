---
id: CfReducible
title: "CfReducible: one configuration is C-reducible"
summary: "`CfReducible cf` says the hypermap built by `cf`'s program is C-reducible for its ring and contract: every contract ring trace lies in the Kempe co-closure of its genuine ring traces."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`CfReducible` is the *semantic* statement. The things that get computed are the Boolean tests `checkReducible`, `checkReducibleAt d` and `checkReducibleNum n`; each is proved to imply `CfReducible` (`check_reducible_valid`, `check_reducible_valid_at`, `check_reducible_valid_num`). A `false` from a test means nothing — the implications go one way."
  - "`KempeCoclosure P et` is not *literally* a Kempe-chain argument. It is `∀ P', KempeClosed P' → P' et → ∃ et', P et' ∧ P' et'`: every Kempe-closed predicate holding of `et` must also hold of something in `P`. Reading that as `et` can be repaired by Kempe flips into a genuine trace is the standard gloss, and it is what the gloss means mathematically, but the Lean statement is the quantified one."
  - "The ring is `cfring cf = (cfmap cf).cpring.reverse`, and `CReducible` is stated for `r.reverse` — so the traces are taken along `(cfring cf).reverse = (cfmap cf).cpring`, with a one-step rotation (`cpring.rotate 1`) in `check_reducible_valid_of_coclosure`. The orientation conventions matter in the Lean and are easy to get backwards in English."
  - "The certificate framework underneath is **not** a port of Coq's. Coq ran a Kempe-closure program on a bytecode VM added to its kernel; Lean has no such VM and `native_decide` was ruled out, so upstream redesigned the computation. See the section below. The mathematics being certified is the same; the computation is not."
widgets:
  - type: reducible
    title: "The Birkhoff diamond: contract, recolour, repair"
    config:
      config: birkhoff-diamond
  - type: reducible
    title: "A toy that is NOT reducible, for contrast"
    config:
      config: nonreducible-toy
quiz:
  - q: "`CfReducible cf` is defined as what?"
    type: choice
    choices:
      - "`checkReducible cf = true`"
      - "`(cfmap cf).map.CReducible (cfring cf) (cfcontract cf)`"
      - "`(cfmap cf).map.FourColorable`"
      - "`cf ∈ theConfigs`"
    answer: 1
    explain: "`def CfReducible (cf : Config) : Prop := (cfmap cf).map.CReducible (cfring cf) (cfcontract cf)` (CfReducible.lean, lines 297-300). `cfmap cf := cpmap cf.prog` builds the pointed hypermap from the program; `cfring` is its boundary ring; `cfcontract` turns the index list `cf.contract` into darts."
  - q: "`Hypermap.CReducible r cc` has two fields. What are they?"
    type: choice
    choices:
      - "`base : G.ValidContract r cc` and `coclosure : ∀ et, G.CcRingTrace cc r.reverse et → KempeCoclosure (G.RingTrace r.reverse) et`"
      - "`planar : G.Planar` and `bridgeless : G.Bridgeless`"
      - "`noncolorable : ¬ G.FourColorable` and `minimal : …`"
      - "`sparse : G.Sparse cc` and `triad : …`"
    answer: 0
    explain: "Coloring.lean, lines 826-838. The second field is the mathematical content: every *contract* ring trace is in the Kempe co-closure of the *genuine* ring traces. The first is well-formedness of the contract (`ValidContract`: off the ring, node-simple, 1 to 4 darts, and a triad in the kernel if exactly 4)."
  - q: "`ValidContract r cc` bounds `cc.length` how?"
    type: choice
    choices: ["`cc.length ≤ 3`", "`1 ≤ cc.length` and `cc.length ≤ 4`", "`cc.length = 4`", "it is unbounded"]
    answer: 1
    explain: "Fields `one_le_size : 1 ≤ cc.length` and `size_le : cc.length ≤ 4`, plus `triad : cc.length = 4 → ∃ x, G.Kernel r x ∧ G.Triad (G.insertE cc) x`. A four-edge contract needs a triad; smaller ones do not."
  - q: "If `checkReducible cf = false`, what follows about `CfReducible cf`?"
    type: choice
    choices:
      - "`¬ CfReducible cf`"
      - "nothing; the soundness theorems are one-directional implications"
      - "`CfReducible cf`"
      - "the configuration is D-reducible instead"
    answer: 1
    explain: "`check_reducible_valid : checkReducible cf = true → CfReducible cf` and similarly for the truncated and numbered variants. Only `not_mem_kempeTree_iff` is an iff, and the cheaper tests (`checkReducibleAt d`, `checkReducibleNum n`) are *strictly weaker* tests — larger trees, harder disjointness — that are nonetheless just as sound."
  - q: "How many traces does a ring of size `n` have, in the packing upstream uses?"
    type: choice
    choices: ["`4 ^ n`", "`3 ^ (n-1)`", "`n!`", "`2 ^ n`"]
    answer: 1
    explain: "From upstream's README: *The ring colourings (traces) of a ring of size `n` become a single natural number with `3^(n-1)` bits.* A ring trace is determined by its first `n-1` entries — `completeTrace et = et ++ [et.sum]` appends the redundant closing colour — and each entry of a proper trace is one of the three nonzero colours, so there are `3^(n-1)` of them. (The check takes `et.length = cprsize cf.prog - 1`.) For `n = 6` that is 243 bits; for `n = 14`, about 1.6 million."
  - q: "The one-chord rule settles how many of the 633 configurations?"
    type: number
    answer: 523
    explain: "Upstream's README: *This one-chord rule settles 523 of the 633 configurations outright… The remaining 110 configurations have residual colourings whose justification needs several chords at once*, and those are certified by a guided mask walk over chromograms. 523 + 110 = 633."
---

## Plain English

```lean
/-- `CfReducible cf` says that `cfmap cf` is semantically C-reducible with the
contract `cfcontract cf`. -/
def CfReducible (cf : Config) : Prop :=
  (cfmap cf).map.CReducible (cfring cf) (cfcontract cf)
```

Unfolding `CReducible` (from `Coloring.lean`):

```lean
structure CReducible (r cc : List D) : Prop where
  base : G.ValidContract r cc
  coclosure : ∀ et : List Color, G.CcRingTrace cc r.reverse et →
    KempeCoclosure (G.RingTrace r.reverse) et
```

Line by line:

- `r` is the **ring**: the cycle of darts around the configuration's boundary. `cc` is the **contract**: between one and four edges inside it, to be pinched shut.
- `base : ValidContract r cc` is hygiene. The contract's edge closure must avoid the ring, be node-simple (no two of its darts on a common vertex), have 1 to 4 darts, and — if exactly 4 — contain a *triad* in the kernel.
- `coclosure` is the content. `G.RingTrace r.reverse et` means: some genuine [four-colouring](#/node/Hypermap.FourColorable) of the configuration has edge [trace](#/node/Color) `et` along the ring. `G.CcRingTrace cc r.reverse et` means the same but for a *contract colouring* — one allowed to give equal colours exactly across the contracted edges. The field says: every contract trace is in the **Kempe co-closure** of the genuine traces.

### In one breath

Here is what reducibility is for. Suppose this patch sat inside the smallest bad map. Pinch its contract edges shut; you get a strictly smaller map, which is therefore four-colourable. Restrict that colouring to the ring around the patch and read off its trace. Now you need to colour the inside of the patch to match — and you may not be able to, directly. But you are allowed to *recolour the outside*: pick two colours, find the chains of countries alternating between them, and swap the two colours along one whole chain. That is a Kempe flip; it leaves the outside a valid colouring but changes the ring trace. Reducibility says: however the outer colouring came out, some sequence of such flips brings the ring trace to one the patch's interior *can* match. So the big map is colourable after all — contradiction, and the patch cannot be there.

`KempeCoclosure` is the exact form of "some sequence of such flips works":

```lean
def KempeClosed (P : List Color → Prop) : Prop :=
  ∀ et, P et → (∀ g : EdgePerm, P (et.map g)) ∧
    ∃ w, matchg [] et w ∧ ∀ et', matchg [] et' w → P et'

def KempeCoclosure (P : List Color → Prop) (et : List Color) : Prop :=
  ∀ P', KempeClosed P' → P' et → ∃ et', P et' ∧ P' et'
```

A Kempe-closed set of traces is stable under colour permutation and under one Kempe flip pattern (a *chromogram* `w`); `et` is in the co-closure of `P` when no Kempe-closed set can contain `et` while avoiding `P` entirely. That is a cleanly checkable fixpoint condition, and `kempeCoclosure_of_rank` turns it into a well-founded descent certificate: a ranked set of traces where each trace answers each of its chromograms with a matching trace that is either already good or of strictly smaller rank.

### The certificate engine, honestly

This is the one place upstream deviates from Coq substantially, and the README is blunt about why:

> Coq settles reducibility by running a Kempe-chain closure program inside its kernel, on a bytecode virtual machine added to Coq for this proof. Lean's kernel has no such VM. The fast alternative, `native_decide`, means trusting the compiler, which was ruled out. Everything here is `decide +kernel`.

So the computation was redesigned around what Lean's kernel is fast at — GMP arithmetic on `Nat` literals:

- **One number per trace set.** The traces of a ring of size `n` are packed as one natural with `3^(n-1)` bits. Kempe flips and colour permutations become shifts, ands, ors and block moves on that number; ranks are bit-sliced planes compared with bit-sliced adders. About ninety wide operations per pair of chord positions, instead of one search per colouring.
- **One chord settles most of it.** That rule disposes of 523 of the 633 configurations, with soundness proved once, generically, in `FourColor/Bulk/`.
- **A guided walk for the other 110.** A walk over chromograms carrying a bitmask over a small universe of traces, pruned at each closed chord, with witnesses and rank levels supplied as data; soundness in `FourColor/Mask*.lean`.

The result: 3.5 core-hours, against an estimated 90 for evaluating Coq's algorithm directly in Lean's kernel.

The checks themselves:

```lean
def checkReducible    (cf : Config)       : Bool
def checkReducibleAt  (d : ℕ) (cf : Config) : Bool   -- depth-d closure tree: weaker, cheaper
def checkReducibleNum (n : ℕ) (cf : Config) : Bool   -- n cycles of the plain iteration
```

each with its own soundness theorem into `CfReducible`. They are *sound, not complete*: a `true` proves reducibility; a `false` proves nothing.

### Where it sits

[Reducibility](#/node/Reducibility) is `CfReducible` for all 633 entries of [theConfigs](#/node/theConfigs). From there, `cfReducible_of_mem` and `not_embed_reducible` (the last theorem of `Embed.lean`) give `redpartSound_theRedpart`, which is the hypothesis every [ExcludedArity](#/node/ExcludedArity) script carries. See [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks) for how the two halves combine, and [Color](#/node/Color) for what a trace is.
