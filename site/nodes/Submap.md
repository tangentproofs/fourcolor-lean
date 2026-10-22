---
id: Submap
title: "Submap: one map refines another"
summary: "`Submap m₁ m₂` is `∀ z, m₁ z ⊆ m₂ z` — pointwise inclusion of relations. For plain maps it says every region of `m₁` sits inside a region of `m₂`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The docstring says *every region of `m₁` lies in a region of `m₂`*. Literally the Lean says something slightly different and simpler: for each point `z`, the set `m₁ z` is a subset of the set `m₂ z`. The docstring's reading is what that amounts to once both maps are plain, since then `m₂ z` really is *the* region of `m₂` containing `z`."
  - "`Submap` is a relation between two `PlaneMap`s, with no plainness, openness or finiteness hypotheses anywhere."
widgets:
  - type: map-color
    title: "A colouring merges regions: each country inside one colour class"
    config: { preset: "nonvacuity", colors: 4, show: ["solve", "adjacency"] }
quiz:
  - q: "`Submap m₁ m₂` unfolds to …"
    type: choice
    choices: ["`∀ z, m₁ z ⊆ m₂ z`", "`∀ z, m₂ z ⊆ m₁ z`", "`m₁ = m₂`", "`∃ z, m₁ z ⊆ m₂ z`"]
    answer: 0
    explain: "RealPlane.lean:128, exactly as written. Note the order: the *sub*map is the first argument and has the smaller regions."
  - q: "In `Coloring m k`, the field `consistent` is `Submap m k`. Which way round is that?"
    type: choice
    choices: ["Each colour class sits inside a region of m", "Each region of m sits inside a colour class of k", "The two have the same regions", "The colour classes are disjoint from the regions"]
    answer: 1
    explain: "`Submap m k` means `∀ z, m z ⊆ k z`: a whole country is contained in one colour class. The docstring on the field says *Regions of `m` get a single colour* (RealPlane.lean:176-177). The other direction would be false — a colour class normally holds several countries."
  - q: "Does `Submap m₁ m₂` imply `cover m₁ ⊆ cover m₂`?"
    type: choice
    choices: ["Yes", "No", "Only if both maps are plain"]
    answer: 0
    explain: "Yes, with no hypotheses: if `z ∈ m₁ z` then `z ∈ m₂ z` by instantiating the ∀ at `z`. Checked in Lean against this build."
  - q: "A `Coloring m k` has both `cover_subset : cover k ⊆ cover m` and `consistent : Submap m k`. What do the two give together?"
    type: choice
    choices: ["`cover k = cover m`", "`k = m`", "`cover k = ∅`", "nothing beyond what each gives alone"]
    answer: 0
    explain: "`cover k = cover m`: `cover_subset` is one inclusion and `consistent` gives the other. Checked in Lean against this build. A colouring is defined on exactly the points the map covers — no more, no fewer."
---

## Plain English

```lean
/-- Every region of `m₁` lies in a region of `m₂`. -/
def Submap (m₁ m₂ : PlaneMap) : Prop := ∀ z, m₁ z ⊆ m₂ z
```

Point by point, `m₁` relates no more than `m₂` does. Unfolded twice:

```
∀ z₁, ∀ z₂, z₂ ∈ m₁ z₁ → z₂ ∈ m₂ z₁
```

*If `z₁` and `z₂` are in the same `m₁`-region, they are in the same `m₂`-region.* `m₂` is the **coarser** map; `m₁` **refines** it.

For plain maps that is the same as the docstring's phrasing. Each region of `m₁` is some set `m₁ z` with `z` covered; the inclusion puts it inside `m₂ z`, which (since `m₂` is plain and `z ∈ m₂ z`) is a genuine region of `m₂`. So the regions of `m₁` are chopped-up pieces of the regions of `m₂`.

### In one breath

`Submap m₁ m₂` means `m₂` is the map you get by rubbing out some of `m₁`'s borders: nothing that was separate gets joined the wrong way round.

### Where it sits

`Submap` has exactly one job in the statement: it is the `consistent` field of [Coloring](#/node/Coloring).

```lean
consistent : Submap m k
```

The colouring `k` is a coarser map than `m`: its regions are the **colour classes**, each a union of countries. Saying `Submap m k` is saying *each country is painted a single colour* — you may not split a country in two. The opposite direction is emphatically not required; a colour class usually contains many far-apart countries, and is typically neither open nor connected.

Combined with the other field `cover_subset : cover k ⊆ cover m`, it pins down the domain exactly: `cover k = cover m` (checked in Lean against this build). The colouring is defined precisely where the map is.

Inside the proof, `Submap` reappears in the finitization machinery (`pmap_mono`, `pmap_submap` in `FourColor/Finitize.lean`) when a map is replaced by a refinement built from grid boxes; see [discretize](#/node/discretize).
