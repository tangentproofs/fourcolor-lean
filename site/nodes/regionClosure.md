---
id: regionClosure
title: "Closure, spelled out with open regions"
summary: "`regionClosure r` collects the points `z` such that *every* open region containing `z` meets `r`. `regionClosure_eq` proves it equals Mathlib's `closure r`, with no hypothesis on `r`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The quantifier runs over open **regions** `u`, not over rectangles. By [IsOpenRegion](#/node/IsOpenRegion) these give the same answer (every open region containing `z` contains a box around `z`), but the Lean says `∀ u : Region, IsOpenRegion u → …`, so read it that way."
  - "`(r ∩ u).Nonempty` means some point lies in both. It does **not** say the point is `z`, and `z` itself need not be in `r`."
widgets:
  - type: region-lab
    title: "Closure of an open square, and of a punctured one"
    config: { region: "punctured-square", show: ["closure", "open"] }
  - type: region-lab
    title: "Two squares sharing an edge: the edge is in both closures"
    config: { region: "touching-squares", show: ["closure", "border"] }
quiz:
  - q: "Does `z ∈ regionClosure r` imply `z ∈ r`?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No — that is the whole point of a closure. The converse does hold: `subset_regionClosure (r : Region) : r ⊆ regionClosure r` (Discretize.lean:154), proved by `fun z hz _ _ hzu => ⟨z, hz, hzu⟩` — the witnessing point of `r ∩ u` is `z` itself."
  - q: "What is `regionClosure ∅`?"
    type: choice
    choices: ["`∅`", "the whole plane", "undefined", "the set of all boundary points"]
    answer: 0
    explain: "`∅`. The whole plane is an open region containing any `z`, and `∅ ∩ univ` is empty, so no `z` qualifies. Checked against this build via `regionClosure_eq` and `closure_empty`. Consequence: if `m z₂ = ∅` then `border m z₁ z₂ = ∅`, so an uncovered point is never [Adjacent](#/node/Adjacent) to anything."
  - q: "Is `(1, 1/2)` in the closure of the open unit square `{0 < x < 1, 0 < y < 1}`?"
    type: choice
    choices: ["Yes", "No"]
    answer: 0
    explain: "Yes. Nonvacuity.lean proves exactly this twice: once via `clA`/`rc0` (`closure RA = Icc 0 1 ×ˢ Icc 0 1`) and once in the `Elementary` section as `e1`, straight from the definition of `regionClosure` with no appeal to Mathlib's `closure` or to `regionClosure_eq`."
  - q: "In `∀ u : Region, IsOpenRegion u → z ∈ u → (r ∩ u).Nonempty`, what is required of `u`?"
    type: choice
    choices: ["That it be an open region containing z", "That it be a rectangle inside r", "That it be an open region meeting r", "That it be any region at all"]
    answer: 0
    explain: "Open and containing `z` are the two hypotheses (RealPlane.lean:69); meeting `r` is the conclusion, not an assumption."
  - q: "`regionClosure_eq (r : Region) : regionClosure r = closure r`. What does it assume about `r`?"
    type: choice
    choices: ["r is open", "r is nonempty", "r is connected", "Nothing"]
    answer: 3
    explain: "Nothing (RealPlane.lean:104). It is proved from `mem_closure_iff` plus `isOpenRegion_iff`, both of which are themselves unconditional."
---

## Plain English

```lean
/-- The closure of a region: points every open neighbourhood of which meets it. -/
def regionClosure (r : Region) : Region :=
  {z | ∀ u : Region, IsOpenRegion u → z ∈ u → (r ∩ u).Nonempty}
```

A point `z` is in the closure of `r` when **you cannot get away from `r` near `z`**: whatever open region `u` you put around `z`, some point of `r` is already inside `u`.

Line by line, `z ∈ regionClosure r` unfolds to:

1. `∀ u : Region` — take any region `u` …
2. `IsOpenRegion u` — … that is [open](#/node/IsOpenRegion) …
3. `z ∈ u` — … and contains `z`;
4. `(r ∩ u).Nonempty` — then `u` already contains a point of `r`.

Note the asymmetry of roles: the witness point of `r ∩ u` need not be `z`, and need not be anywhere near the centre — only inside `u`.

### In one breath

The closure of a blob is the blob together with everything it touches: every spot where, no matter how far you zoom in, some of the blob is still visible.

### Small instances

| `r` | `regionClosure r` |
|---|---|
| `∅` | `∅` |
| the open unit square | the closed unit square `[0,1] × [0,1]` (`clA`, Nonvacuity.lean:129) |
| the open square minus its centre | the closed unit square — the puncture fills in |
| the whole plane | the whole plane |

Always `r ⊆ regionClosure r` (`subset_regionClosure`, Discretize.lean:154).

### Agreement with Mathlib

```lean
theorem regionClosure_eq (r : Region) : regionClosure r = closure r
```

RealPlane.lean:104, unconditional. The proof is `mem_closure_iff` plus [isOpenRegion_iff](#/node/IsOpenRegion) and a `Set.inter_comm` to line up the two conventions (`r ∩ u` versus `u ∩ r`).

The development does not simply take this for granted where it matters most: the `Elementary` section at the end of `FourColor/Nonvacuity.lean` re-derives the four closure facts behind one concrete adjacency (`e1`–`e4`, at the point `(1, ½)`) directly from `regionClosure`, using neither Mathlib's `closure` nor `regionClosure_eq`. So the non-vacuity witness does not rest on the bridging lemma being right.

### Where it sits

Closure is the one topological notion that the *statement* needs beyond openness, and it is needed only to say where two countries touch:

- [border](#/node/border) `m z₁ z₂` is `regionClosure (m z₁) ∩ regionClosure (m z₂)`;
- [cornerMap](#/node/cornerMap) keeps exactly the regions whose closure contains a given point;
- [notCorner](#/node/notCorner) counts those regions and allows at most two;
- [Adjacent](#/node/Adjacent) then asks for a non-corner point in the common border.
