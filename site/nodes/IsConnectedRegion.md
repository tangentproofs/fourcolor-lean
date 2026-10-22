---
id: IsConnectedRegion
title: "Connected: two open sets that cover it must overlap"
summary: "`IsConnectedRegion r` says that whenever two open regions cover `r` and each meets `r`, those two open regions intersect *somewhere*. For open `r` this is exactly Mathlib's `IsPreconnected`."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The conclusion is `(u ∩ v).Nonempty`, not `(u ∩ v ∩ r).Nonempty`. Mathlib's `IsPreconnected` demands the meeting point be *in r*. So the elementary notion is a priori weaker, and the Lean reflects that: `isConnectedRegion_of_isPreconnected` holds for every region, while the converse `isConnectedRegion_iff_isPreconnected` takes `(hr : IsOpenRegion r)`. This page does not claim the two differ on some non-open region — only that the Lean proves the equivalence just for open ones."
  - "It is *pre*connectedness: the empty region counts as connected here, whereas Mathlib's `IsConnected` also demands nonemptiness. `simpleMap_iff` therefore states `∀ z, IsPreconnected (m z)`, not `IsConnected`."
widgets:
  - type: region-lab
    title: "Two disjoint squares: a separation you can see"
    config: { region: "two-squares", show: ["connected", "open"] }
  - type: map-color
    title: "Why countries must be connected: a two-piece empire"
    config: { preset: "islands", colors: 4, show: ["connected", "adjacency"] }
quiz:
  - q: "Where must `u` and `v` meet, according to the Lean?"
    type: choice
    choices: ["Anywhere in the plane", "Inside r", "On the boundary of r", "At a point of u ∪ v outside r"]
    answer: 0
    explain: "The conclusion is `(u ∩ v).Nonempty` (RealPlane.lean:74) — plain intersection, no mention of `r`. Mathlib's `IsPreconnected s` instead concludes `(s ∩ (u ∩ v)).Nonempty`. The gap is why the converse direction needs `r` open."
  - q: "Which direction of the equivalence with `IsPreconnected` needs `r` to be open?"
    type: choice
    choices: ["`IsPreconnected r → IsConnectedRegion r`", "`IsConnectedRegion r → IsPreconnected r`", "Both", "Neither"]
    answer: 1
    explain: "`isConnectedRegion_of_isPreconnected {r : Region} (h : IsPreconnected r)` has no hypothesis on `r` (RealPlaneMathlib.lean:26). `isConnectedRegion_iff_isPreconnected {r : Region} (hr : IsOpenRegion r)` does (RealPlaneMathlib.lean:37); its proof applies the elementary condition to `u ∩ r` and `v ∩ r`, which are open only because `r` is."
  - q: "Is the empty region connected in this sense?"
    type: choice
    choices: ["Yes", "No"]
    answer: 0
    explain: "Yes, vacuously: `isConnectedRegion_empty` (Finitize.lean:100) derives a contradiction from the hypothesis `(u ∩ r).Nonempty`. This is needed because `SimpleMap.isConnected` is demanded at every point, including uncovered ones whose region is `∅`."
  - q: "Take `r` to be two disjoint open squares. Is `IsConnectedRegion r` true?"
    type: choice
    choices: ["Yes", "No"]
    answer: 1
    explain: "No. Checked in Lean against this build with the boxes `(0,1)×(0,1)` and `(2,3)×(0,1)`: taking `u` and `v` to be the two boxes, they cover `r`, each meets `r`, and `u ∩ v = ∅`."
  - q: "Does `IsConnectedRegion r` require `r` to be nonempty or open?"
    type: choice
    choices: ["Both", "Nonempty only", "Open only", "Neither"]
    answer: 3
    explain: "Neither; the definition (RealPlane.lean:72-74) takes a bare `r : Region`. Openness is a hypothesis of the *agreement lemma*, not of the definition."
---

## Plain English

```lean
/-- A region is connected when it cannot be split by two open sets. -/
def IsConnectedRegion (r : Region) : Prop :=
  ∀ u v : Region, IsOpenRegion u → IsOpenRegion v → r ⊆ u ∪ v →
    (u ∩ r).Nonempty → (v ∩ r).Nonempty → (u ∩ v).Nonempty
```

The definition says what it would take to *cut* `r` in two, and then forbids it. Reading the hypotheses in order:

1. `u v : Region` with `IsOpenRegion u`, `IsOpenRegion v` — two [open](#/node/IsOpenRegion) candidate halves;
2. `r ⊆ u ∪ v` — between them they cover all of `r`;
3. `(u ∩ r).Nonempty` and `(v ∩ r).Nonempty` — each half actually catches some of `r`.

If all that holds, the conclusion is `(u ∩ v).Nonempty`: the two halves were never really separate — they overlap. A disconnected region is one where you *can* find `u` and `v` doing all three jobs with nothing in common.

### In one breath

A region is connected if it is one piece: you can't throw two non-overlapping open blankets over it so that each blanket covers some of it.

### The detail that matters

Mathlib's `IsPreconnected s` concludes `(s ∩ (u ∩ v)).Nonempty` — the overlap must happen *inside* `s`. The elementary version only asks that `u` and `v` overlap *somewhere in the plane*. That is a weaker demand on `u, v`, hence a weaker property of `r`, which is why:

| lemma | hypothesis on `r` | file |
|---|---|---|
| `isConnectedRegion_of_isPreconnected` | none | RealPlaneMathlib.lean:26 |
| `isConnectedRegion_iff_isPreconnected` | `IsOpenRegion r` | RealPlaneMathlib.lean:37 |

The proof of the hard direction is short and shows exactly where openness is spent: given a Mathlib separation `u, v` of `r`, it feeds the *shrunken* sets `u ∩ r` and `v ∩ r` to the elementary condition. Those are open only because `r` is open, and a point of `(u ∩ r) ∩ (v ∩ r)` is automatically inside `r`. The module docstring puts it as: *openness is what lets a separation of the region by two open sets be shrunk to a pair of disjoint open sets.*

Since [SimpleMap](#/node/SimpleMap) requires every region to be open anyway, this covers every region the theorem speaks about, and `simpleMap_iff` (RealPlaneMathlib.lean:51) packages the translation:

```lean
SimpleMap m ↔ PlainMap m ∧ (∀ z, IsOpen (m z)) ∧ ∀ z, IsPreconnected (m z)
```

### Where it sits

Connectedness is the `isConnected` field of [SimpleMap](#/node/SimpleMap), and it is not decoration. Without it the theorem is false: an *empire* whose colonies are separate pieces of the plane but must share one colour can force five or more colours. The widget above shows the shape of that counterexample. Nothing else in the statement layer uses `IsConnectedRegion`; inside the proof it reappears as `connected_matte` when the discretisation step ([discretize](#/node/discretize)) checks that the approximating unions of boxes are still single pieces.
