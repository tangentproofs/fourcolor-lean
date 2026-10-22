---
id: Adjacent
title: "Adjacent: distinct regions sharing a non-corner border point"
summary: "`Adjacent m z₁ z₂` is a conjunction: `z₂ ∉ m z₁` (different regions) **and** the common border contains a point that is not a corner. Touching at a single corner does not count."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "Adjacency is not symmetric by definition — the two conjuncts are stated with `z₁` on the left. Symmetry is the theorem `Adjacent.symm'` (Discretize.lean:665), and it needs `PlainMap m`."
  - "The first conjunct `z₂ ∉ m z₁` says *not the same region*. It also holds vacuously when `z₁` is uncovered, but then `m z₁ = ∅`, `regionClosure ∅ = ∅` and the second conjunct fails, so no adjacency arises."
  - "`Adjacent` is a definition, not a hypothesis of the theorem. That it is satisfiable at all is shown separately, in `FourColor/Nonvacuity.lean`, which is **not** built on this box."
widgets:
  - type: map-color
    title: "Checkerboard: diagonal squares meet only at a corner, so are not adjacent"
    config: { preset: "checkerboard", colors: 4, show: ["adjacency", "corners", "solve"] }
  - type: region-lab
    title: "Four quadrants: a corner point versus an edge point"
    config: { region: "four-quadrants", show: ["corner", "border", "closure"] }
quiz:
  - q: "Which does `Adjacent m z₁ z₂` require?"
    type: choice
    choices: ["only that the two regions are different", "only that the two closures meet", "that the two regions are different **and** their closures share a non-corner point", "that the two regions overlap"]
    answer: 2
    explain: "`z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty` (RealPlane.lean:165-166). Both conjuncts, and the border point must be in [notCorner](#/node/notCorner)."
  - q: "Two diagonally opposite squares of a checkerboard touch at exactly one point. Are they `Adjacent`?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No. Their [border](#/node/border) is that single point, but four regions have it in their closure, so it is a corner and `notCorner m ∩ border m z₁ z₂` is empty. Without this the theorem would be false — arbitrarily many wedges can be run into one point."
  - q: "Is `Adjacent m z₁ z₂ → Adjacent m z₂ z₁` true by definition?"
    type: choice
    choices: ["Yes, by `rfl`", "No, it is a theorem and it needs `PlainMap m`", "No, and it is false in general"]
    answer: 1
    explain: "`Adjacent.symm' (hm : PlainMap m₀)` (Discretize.lean:665). The border half is just `Set.inter_comm`; the first conjunct needs `hm.symm` to turn `z₁ ∉ m z₂` into `z₂ ∉ m z₁`. `Nonvacuity.adjacent_symm` proves the same thing locally."
  - q: "`m` is plain and `z₁` is uncovered, so `m z₁ = ∅`. Can `Adjacent m z₁ z₂` hold?"
    type: choice
    choices: ["Yes, since `z₂ ∉ ∅` holds", "No"]
    answer: 1
    explain: "No. The first conjunct does hold vacuously, but `border m z₁ z₂ = regionClosure ∅ ∩ … = ∅` (checked against this build: `regionClosure ∅ = ∅`), so the second conjunct fails."
  - q: "Must the shared non-corner border point belong to one of the two regions?"
    type: choice
    choices: ["Yes, to `m z₁`", "Yes, to one of them", "No"]
    answer: 2
    explain: "No — it only has to be in `notCorner m ∩ border m z₁ z₂`, i.e. in both *closures*. For a simple map, with open disjoint regions, a point in two different closures is in neither region; it is uncovered."
---

## Plain English

```lean
/-- Two regions are adjacent when they are distinct and share a non-corner
border point. -/
def Adjacent (m : PlaneMap) (z₁ z₂ : Point) : Prop :=
  z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty
```

Two conditions, both needed:

1. **`z₂ ∉ m z₁`** — `z₁` and `z₂` are *not* in the same country. (For a plain map this is exactly `m z₁ ≠ m z₂` when both points are covered.)
2. **`(notCorner m ∩ border m z₁ z₂).Nonempty`** — there is a point `b` that is in the [closure](#/node/regionClosure) of both countries ([border](#/node/border)) and at which at most two countries meet ([notCorner](#/node/notCorner)).

Condition 2 is the one that earns its keep. Without the `notCorner` factor, *touching anywhere* would make two countries neighbours, and you could arrange a hundred pie slices all meeting at the origin, pairwise adjacent — no fixed number of colours would suffice. Requiring a *non-corner* contact point is this development's way of saying what classical statements say with *"share a boundary arc, not just a point"*.

### In one breath

Two countries are neighbours if they are different countries and you can stand somewhere on the fence between them where only those two countries show up.

### Edge cases the definition decides

| situation | adjacent? |
|---|---|
| same region | no — first conjunct fails |
| `z₁` uncovered (`m z₁ = ∅`) | no — border is empty |
| regions touching only at a point where 3+ regions meet | no — that point is a corner |
| regions touching only at a point where exactly 2 regions meet | **yes** — a single non-corner contact point is enough |
| regions sharing a whole segment of fence | yes |
| a region with itself, `z` covered | no — `z ∈ m z` contradicts the first conjunct (checked against this build) |

### Facts about it

| lemma | says | file |
|---|---|---|
| `Adjacent.symm'` | symmetric, for plain maps | Discretize.lean:665 |
| `Adjacent.congr` | depends only on the two regions, not on the representatives | Finitize.lean:81 |
| `Nonvacuity.adjacent_pmap` | how to prove an adjacency: exhibit `b` and show no third region closes on it | Nonvacuity.lean:78 |
| `Nonvacuity.adjAB` … `adjCD` | six concrete adjacencies among four plane regions | Nonvacuity.lean |

### Where it sits

`Adjacent` appears once in the statement layer, as the last field of [Coloring](#/node/Coloring):

```lean
adjacent : ∀ z₁ z₂, Adjacent m z₁ z₂ → z₂ ∉ k z₁
```

— adjacent regions never share a colour. It is the only constraint on a colouring that has any content, and the reason the theorem is not trivially true for every map: `FourColor/Nonvacuity.lean` exhibits four open connected regions of the plane that are pairwise adjacent, so by pigeonhole (`not_colorable`) that map is not `ColorableWith 3`. Inside the proof, `exists_adjbox` turns an adjacency into a rectangle straddling the frontier, which is how adjacency survives [discretize](#/node/discretize) into the finite combinatorial setting of [Hypermap](#/node/Hypermap).
