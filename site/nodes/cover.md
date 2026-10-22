---
id: cover
title: "cover: the points the map actually speaks about"
summary: "`cover m = {z | z ∈ m z}`: the points that lie in their own region. Everything else — border points, typically — is uncovered, and a map is never required to cover the whole plane."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "`cover m` is a [Region](#/node/Region) (a set of points), not a number and not a proposition. *A map covers the plane* would be `cover m = Set.univ`, which nothing in the statement requires."
  - "`z ∈ cover m` and `z ∈ m z` are the same proposition by definition — `mem_cover_iff` (Finitize.lean:65) is `Iff.rfl`. Proofs use the two spellings interchangeably."
widgets:
  - type: region-lab
    title: "Two squares sharing an edge: the shared edge is in neither"
    config: { region: "touching-squares", show: ["border", "closure"] }
quiz:
  - q: "`z ∈ cover m` unfolds to which proposition?"
    type: choice
    choices: ["`m z ≠ ∅`", "`z ∈ m z`", "`∀ w, w ∈ m z`", "`∃ w, z ∈ m w`"]
    answer: 1
    explain: "Literally `{z | z ∈ m z}` (RealPlane.lean:125); `mem_cover_iff : z ∈ cover m ↔ z ∈ m z` is proved by `Iff.rfl` (Finitize.lean:65). For a *plain* map the first option happens to be equivalent, but it is not the definition."
  - q: "Must a `SimpleMap` cover the whole plane?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No. `SimpleMap` has three fields — `plain`, `isOpen`, `isConnected` (RealPlane.lean:134-141) — and none mentions `cover`. The borders between countries are exactly the points left uncovered."
  - q: "`m` is plain and `z₂ ∈ m z₁`. Which points are covered?"
    type: choice
    choices: ["z₁ only", "z₂ only", "both", "neither necessarily"]
    answer: 2
    explain: "`PlainMap.mem_cover_left` and `PlainMap.mem_cover_right` (Finitize.lean:72, :76): `symm` and `trans` push membership back to each endpoint."
  - q: "What is `cover (fun _ => ∅)`?"
    type: choice
    choices: ["the whole plane", "`∅`", "a single point", "undefined"]
    answer: 1
    explain: "`∅`: no `z` satisfies `z ∈ ∅`. That map is a perfectly good `SimpleMap`, and `AtMostRegions 0` holds of it — checked against this build, `AtMostRegions 0 m ↔ cover m = ∅`."
---

## Plain English

```lean
/-- The region covered by a map. -/
def cover (m : PlaneMap) : Region := {z | z ∈ m z}
```

One line, and it is the hinge of the whole statement layer. A [plane map](#/node/PlaneMap) `m` hands each point a region. **`cover m` is the set of points that are actually in the region they were handed.**

For a [plain map](#/node/PlainMap) the dichotomy is sharp:

- if `z ∈ cover m`, then `m z` is a genuine country and `z` is one of its inhabitants;
- if `z ∉ cover m`, then `m z = ∅` (checked in Lean against this build) — `z` lives in no country at all.

That second case is not pathology, it is the point. The frontier between two countries has to be somewhere, and in this model it is *nowhere*: the countries are open regions, the lines between them are uncovered points.

### In one breath

`cover m` is the land. Everything else — the fences — belongs to no country.

### Edge cases

| `m` | `cover m` |
|---|---|
| `fun _ => ∅` | `∅` |
| `fun _ => Set.univ` | the whole plane (by `rfl`) |
| four open regions with gaps between them | the four regions; the gaps and their boundaries are uncovered |

### Where it sits

`cover` appears in four places, and in each one it restricts an obligation to the points that matter:

- [AtMostRegions](#/node/AtMostRegions) counts regions by asking only that **covered** points be hit by one of `n` representatives;
- [Coloring](#/node/Coloring) requires `cover k ⊆ cover m` — the colouring may not invent colour for points the map leaves out. Together with its `consistent : Submap m k` field this forces `cover k = cover m` exactly (checked against this build);
- [notCorner](#/node/notCorner) counts, via [cornerMap](#/node/cornerMap), only the **covered** points whose region closes up on a given spot;
- inside the proof, [discretize](#/node/discretize) and the finitization lemmas work point by point over `cover m₀`.
