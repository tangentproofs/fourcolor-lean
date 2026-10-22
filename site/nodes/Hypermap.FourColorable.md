---
id: Hypermap.FourColorable
title: "Four-colourable hypermap"
summary: "`G.FourColorable` says some function `k : D → Color` is constant on every face of `G` and takes different values at the two ends of every edge."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The colouring is a function on *darts*, not on faces. `Coloring.face : ∀ x, k (G.face x) = k x` is what makes it a face colouring; without that field it would say nothing about faces at all."
  - "`Coloring.edge : ∀ x, k (G.edge x) ≠ k x` compares `x` with `edge x` only — one step, not the whole edge orbit. For a *plain* map (`edge` an involution) that is the same thing; for a general hypermap it is weaker than asking the whole `edge` orbit to be rainbow."
  - "This is the *map* colouring (constant on faces). The dual notion, `GraphColoring`, is constant on *nodes*; `coloring_dual_iff` says colouring `G.dual` is graph-colouring `G`. The four-colour theorem is about the map version."
  - "Nothing here says the four colours are all used, or that `G` is planar. A hypermap can be four-colourable and have genus 7."
  - "Four-colourability of a finite hypermap is *decidable* (`Hypermap.decidableFourColorable`), by searching all `4 ^ |D|` functions. Nothing in the development actually uses that instance (its `usedBy` is empty): brute force is hopeless at any interesting size, which is why the reducibility engine exists."
widgets:
  - type: hypermap
    title: "Colour the faces of a tetrahedron"
    config:
      preset: tetrahedron
      show: [cycles, coloring, plain, cubic]
  - type: kempe
    title: "Kempe flips: repairing a colouring"
    config:
      preset: cube
      mode: faces
quiz:
  - q: "`G.FourColorable` unfolds to what?"
    type: choice
    choices:
      - "`∀ k : D → Color, G.Coloring k`"
      - "`∃ k : D → Color, G.Coloring k`"
      - "`∃ k : D → Fin 4, G.Coloring k`"
      - "`G.genus = 0`"
    answer: 1
    explain: "`def FourColorable : Prop := ∃ k : D → Color, G.Coloring k` (Coloring.lean, lines 78-79). An existential over functions from darts to the four-element type [Color](#/node/Color)."
  - q: "`Hypermap.Coloring k` has exactly two fields. What are they?"
    type: choice
    choices:
      - "`∀ x, k (G.edge x) ≠ k x` and `∀ x, k (G.face x) = k x`"
      - "`∀ x, k (G.node x) = k x` and `∀ x, k (G.edge x) ≠ k x`"
      - "`∀ x, k (G.face x) ≠ k x` and `∀ x, k (G.edge x) = k x`"
      - "injectivity of `k` and surjectivity of `k`"
    answer: 0
    explain: "`structure Coloring (k : D → Color) : Prop where edge : ∀ x, k (G.edge x) ≠ k x; face : ∀ x, k (G.face x) = k x` (Coloring.lean, lines 71-76). Constant on faces, different across edges."
  - q: "Is the hypermap with a single dart and all three permutations the identity four-colourable?"
    type: choice
    choices: ["yes", "no"]
    answer: 1
    explain: "No. `Coloring.edge` would require `k (edge x) ≠ k x`, i.e. `k x ≠ k x`. (Checked in Lean: `rintro ⟨k, hk⟩; exact hk.edge () rfl`.) It is also not bridgeless, consistent with `FourColorable.bridgeless`: a colourable map is bridgeless."
  - q: "Is the hypermap on the *empty* dart type four-colourable?"
    type: choice
    choices: ["yes, vacuously", "no", "only if it is planar"]
    answer: 0
    explain: "Yes. Both fields are vacuous. This is the base case of the induction in `Combinatorial.lean`: `⟨fun _ => Color.c0, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩`. See [fourColorTheorem_of](#/node/fourColorTheorem_of)."
  - q: "Which way does `FourColorable` relate to bridgelessness?"
    type: choice
    choices:
      - "bridgeless implies four-colourable"
      - "four-colourable implies bridgeless (`FourColorable.bridgeless`)"
      - "they are equivalent"
      - "they are unrelated"
    answer: 1
    explain: "`Hypermap.FourColorable.bridgeless`. If some face contained both ends of an edge, `Coloring.face` would force those two darts the same colour and `Coloring.edge` would forbid it. The converse is false in general and is a *theorem about planar maps* — it is the four colour theorem itself, in the hypermap form `fourColorable_of_no_minimalCounterExample`."
  - q: "Four-colourability of a finite hypermap is…?"
    type: choice
    choices:
      - "undecidable"
      - "decidable, by `Hypermap.decidableFourColorable`"
      - "decidable only for plain maps"
      - "decidable only for planar maps"
    answer: 1
    explain: "`Hypermap.decidableFourColorable` exists, since `D → Color` is a finite type with a decidable predicate on it. Deciding it this way costs `4 ^ |D|`, which is why the reducibility engine exists and why no declaration in the development uses this instance — see [CfReducible](#/node/CfReducible)."
---

## Plain English

```lean
/-- A map colouring: one colour per face, different across every E-link. -/
structure Coloring (k : D → Color) : Prop where
  edge : ∀ x, k (G.edge x) ≠ k x
  face : ∀ x, k (G.face x) = k x

/-- A hypermap is four-colourable when it has a map colouring. -/
def FourColorable : Prop := ∃ k : D → Color, G.Coloring k
```

Line by line:

- `k : D → Color` assigns one of the [four colours](#/node/Color) to every [dart](#/node/Hypermap). Not to every face — to every dart.
- `face : ∀ x, k (G.face x) = k x` says `k` doesn't change when you walk one step along a face border. So `k` *is* constant on each face orbit (the general fact is `congr_of_sameCycle`), and therefore really is a colouring of the countries.
- `edge : ∀ x, k (G.edge x) ≠ k x` says the two sides of an edge get different colours. For a plain map (edges of exactly two darts) that is exactly "neighbouring countries differ".
- `FourColorable` is the existential. It asserts a colouring exists; it says nothing about how many there are, nor that all four colours are used.

### In one breath

Hand out one of four colours to every little arrow in the map. Rule one: walking along the border of a country must never change the colour in your hand — so each country has a single colour. Rule two: hopping across an edge to the arrow facing you must always change it — so neighbouring countries differ. A map is four-colourable when such a hand-out exists. Notice rule two makes the one-arrow map impossible (hop across and you're back where you started, needing to differ from yourself) — which is the same as saying it has a *bridge*.

### The dual, and why it matters

```lean
theorem coloring_dual_iff (k : D → Color) : G.dual.Coloring k ↔ G.GraphColoring k
```

`GraphColoring` is the same two conditions with `node` in place of `face`: constant on vertices, different across edges. That is ordinary graph colouring. So "four-colour the faces of `G`" and "four-colour the vertices of the dual of `G`" are literally the same statement, and `fourColorable_dual_iff` makes the translation. The four-colour theorem is the face version here, matching the plane statement where [Adjacent](#/node/Adjacent) regions must differ.

### Where it sits

This is the conclusion of the entire combinatorial half:

- [discretize](#/node/discretize) produces a hypermap `G` with `G.FourColorable → ColorableWith 4 m`.
- `Hypermap.fourColorable_of_no_minimalCounterExample` supplies `G.FourColorable` for any planar bridgeless `G`, by induction on darts — see [fourColorTheorem_of](#/node/fourColorTheorem_of).
- The negation of it is the second field of [Hypermap.MinimalCounterExample](#/node/Hypermap.MinimalCounterExample): `noncolorable : ¬ H.FourColorable`.

And the reducibility machinery is all about *repairing* colourings: `CcColoring` is a colouring that is allowed to identify colours across a *contract* of edges, and `KempeCoclosure` (in `Chromogram.lean`) is the precise sense in which a contract colouring can be pushed back to a genuine one by Kempe flips. See [CfReducible](#/node/CfReducible).
