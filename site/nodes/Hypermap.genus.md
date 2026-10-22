---
id: Hypermap.genus
title: "Genus: Euler's formula as a definition"
summary: "`G.genus = (EulerLhs − EulerRhs) / 2` where `EulerLhs = 2·(components) + (darts)` and `EulerRhs = (edge orbits) + (node orbits) + (face orbits)`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`genus` is truncated natural subtraction and division. That it is *exact* — `EulerLhs = 2·genus + EulerRhs`, so neither operation loses information — is a separate theorem, `Hypermap.evenGenus` in `Euler.lean`, proved for every hypermap on a `Fintype` by induction on darts via the Walkup construction. The definition alone does not give you the Euler relation."
  - "Consequently `genus = 0` on its own does not immediately say `EulerLhs = EulerRhs`; it says `EulerLhs - EulerRhs < 2` in truncated arithmetic. With `evenGenus` it does say exactly `EulerLhs = EulerRhs`. Anything reading `Planar` as the Euler identity is leaning on `evenGenus`."
  - "`noncomputable`, because `compCount` and `cycleCount` are `Nat.card` of a quotient."
  - "`genus` is defined for any `D : Type*`, finite or not; on an infinite dart type `Nat.card D = 0` and the value is junk. Every use in the proof carries `[Finite D]` or `[Fintype D]`."
  - "The name is justified by the topology — a hypermap of genus `g` embeds in an orientable surface with `g` holes — but *that* is literature, not Lean. Lean proves only the arithmetic facts and the combinatorial Jordan property `Hypermap.Planar.jordan`."
widgets:
  - type: hypermap
    title: "The tetrahedron: 2·1 + 12 = 6 + 4 + 4, genus 0"
    config:
      preset: tetrahedron
      show: [cycles, euler, planar]
  - type: hypermap
    title: "A genus-1 example: the same count comes out two short"
    config:
      preset: torus
      show: [cycles, euler, planar]
quiz:
  - q: "Write out `G.EulerLhs`."
    type: choice
    choices:
      - "`Nat.card D - 2 * G.compCount`"
      - "`2 * G.compCount + Nat.card D`"
      - "`2 + Nat.card D`"
      - "`cycleCount G.edge + cycleCount G.node + cycleCount G.face`"
    answer: 1
    explain: "`noncomputable def EulerLhs : ℕ := 2 * G.compCount + Nat.card D` (Hypermap.lean, line 290). `compCount` is `Nat.card (Quotient G.gcompSetoid)`, the number of connected components under the link relation `GLink`."
  - q: "Write out `G.EulerRhs`."
    type: choice
    choices:
      - "`cycleCount G.edge + (cycleCount G.node + cycleCount G.face)`"
      - "`cycleCount G.node + cycleCount G.face`"
      - "`2 * cycleCount G.face`"
      - "`Nat.card D / 2`"
    answer: 0
    explain: "`noncomputable def EulerRhs : ℕ := cycleCount G.edge + (cycleCount G.node + cycleCount G.face)` (Hypermap.lean, line 293), where `cycleCount f = Nat.card (Quotient (SameCycle.setoid f))` — the number of orbits of `f`."
  - q: "A connected map on the sphere with `V = 4`, `E = 6`, `F = 4` (the tetrahedron). What is its genus, by the definition?"
    type: number
    answer: 0
    explain: "Darts `= 2E = 12`, one component. `EulerLhs = 2·1 + 12 = 14`; `EulerRhs = 6 + 4 + 4 = 14`; `genus = (14 - 14)/2 = 0`."
  - q: "A connected map with 24 darts, 12 edge orbits, 8 node orbits and 4 face orbits. Genus?"
    type: number
    answer: 1
    explain: "`EulerLhs = 2·1 + 24 = 26`, `EulerRhs = 12 + 8 + 4 = 24`, so `genus = (26 - 24)/2 = 1`. In the classical form `V - E + F = 2 - 2g`: `8 - 12 + 4 = 0 = 2 - 2·1`, a map on the torus."
  - q: "Is `G.genus = 0` *by definition* the same as `G.EulerLhs = G.EulerRhs`?"
    type: choice
    choices:
      - "yes, directly"
      - "no: natural subtraction truncates, so `genus = 0` only means `EulerLhs - EulerRhs < 2`; the identity needs `Hypermap.evenGenus`"
      - "no, they are unrelated"
      - "yes, provided the map is connected"
    answer: 1
    explain: "`genus := (EulerLhs - EulerRhs) / 2` in ℕ. `def EvenGenus : Prop := G.EulerLhs = 2 * G.genus + G.EulerRhs` is stated separately precisely because it needs proof, and `theorem evenGenus [Fintype D] (G : Hypermap D) : G.EvenGenus` in `Euler.lean` supplies it for every hypermap."
  - q: "Which permutation's orbit count does *not* appear in `EulerRhs`?"
    type: choice
    choices: ["`edge`", "`node`", "`face`", "none — all three appear, symmetrically"]
    answer: 3
    explain: "All three appear, and that symmetry is the reason the `Hypermap` structure carries three permutations instead of two. It makes `genus_dual`, `genus_mirror`, `genus_permN`, `genus_permF` all trivial — the derived maps just permute the roles."
---

## Plain English

The genus counts the holes in the surface a map needs. Zero means it fits on a sphere (equivalently, on a plane). One means it needs a torus.

```lean
noncomputable def EulerLhs : ℕ := 2 * G.compCount + Nat.card D
noncomputable def EulerRhs : ℕ := cycleCount G.edge + (cycleCount G.node + cycleCount G.face)
noncomputable def genus : ℕ := (G.EulerLhs - G.EulerRhs) / 2
```

Line by line:

- `Nat.card D` is the number of [darts](#/node/Hypermap).
- `G.compCount` is `Nat.card (Quotient G.gcompSetoid)` — the number of connected components, where two darts are linked when one is the image of the other under `edge`, `node` or `face`.
- `cycleCount f` is `Nat.card (Quotient (SameCycle.setoid f))`, the number of orbits of the permutation `f`. So `cycleCount G.edge` is the number of edges, `cycleCount G.node` the number of vertices, `cycleCount G.face` the number of faces.
- `genus` is half the gap between the two sides.

So the defining relation, once you know it is exact, is

> `2·(components) + (darts) = (edges) + (vertices) + (faces) + 2·genus`

For an ordinary map, darts `= 2E`, so with one component this is `2 + 2E = E + V + F + 2g`, i.e. the familiar `V − E + F = 2 − 2g`.

### In one breath

Count four things about your map: how many little arrows there are, how many edges, how many corners, how many countries. Add corners, edges and countries together; compare with the arrows plus two. On a sphere the two numbers agree exactly — that is Euler's `V − E + F = 2`, written so that the three permutations of a hypermap are treated identically. Every hole you punch in the surface lets you draw a map where the right-hand side falls two short, and the genus is half that shortfall. Flat maps are exactly the ones with no shortfall.

### The exactness is a theorem, not a definition

This is the one subtlety worth being pedantic about. `genus` is defined with `ℕ` subtraction, which truncates at zero, and `ℕ` division, which rounds down. So from the definition alone, `genus = 0` only tells you `EulerLhs - EulerRhs < 2`.

The real content is in `Euler.lean`:

```lean
def EvenGenus : Prop := G.EulerLhs = 2 * G.genus + G.EulerRhs     -- Hypermap.lean
theorem evenGenus {D : Type u} [Fintype D] (G : Hypermap D) : G.EvenGenus  -- Euler.lean
```

proved by induction on `Fintype.card D` using the **Walkup construction** (deleting one dart, `Walkup.lean`) and the fact that multiplying a permutation by a transposition changes its orbit count by exactly one — with `Equiv.Perm.sign` deciding the direction. Upstream singles that out as the place where using Mathlib's `Perm` instead of MathComp's hand-rolled orbit theory actually shortens the proof. `eulerRhs_le_eulerLhs` (the Euler *inequality*) and `two_mul_genus` fall out of it.

### Where it sits

[Hypermap.Planar](#/node/Hypermap.Planar) is `genus = 0`, and that is how planarity enters the four-colour proof: as arithmetic on orbit counts. From there, `Hypermap.Planar.jordan` (`Jordan.lean:643`, the last theorem of that 650-line file, by an induction on the dart count in `jordan_of_card_le`) gives the combinatorial Jordan curve property, which is what the configuration and discharging machinery actually uses. The reverse implication `Jordan → Planar` is one of the two Coq results upstream deliberately did not port, since nothing needs it.

`genus` is `usedBy` 21 declarations, mostly the invariance lemmas (`genus_dual`, `genus_mirror`, `genus_permN`, `genus_permF`, `genus_cube`, `genus_walkupE_eq`) that let the proof move between a map and its relatives without recomputing anything. See also [Hypermap](#/node/Hypermap) for what the three permutations are.
