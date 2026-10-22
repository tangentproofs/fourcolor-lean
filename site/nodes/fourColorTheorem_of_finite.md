---
id: fourColorTheorem_of_finite
title: "Compactness: from finite maps to all maps"
summary: "If every simple map with finitely many regions is four-colourable, then so is every simple map — the limit colouring is read off an ultrafilter on the levels of a grid-point exhaustion."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The name says *compactness*, but no topological compactness theorem is invoked. The work is done by `Ultrafilter.of Filter.atTop` and the fact that an ultrafilter containing a finite union contains one of its parts (`U.finite_biUnion_mem_iff`). That is the same idea — a finitely-consistent family of constraints has a simultaneous solution — presented filter-theoretically."
  - "Choice is used freely: `classical`, four uses of `choose`, and the ultrafilter itself. Coq's `finitize.v` goes to great lengths to avoid this, building the limit as the union of a chain of lexicographically minimal prefix colourings (`prefix_coloring`, `minimal`, `extensible`, `limit_coloring`, ~250 lines). Upstream drops all of it. So this theorem is genuinely non-constructive here, where Coq's was not."
  - "The general statement is `compactness_extension` with an arbitrary number of colours `nc`; `fourColorTheorem_of_finite` is just `nc := 4`."
  - "`AtMostRegions n m` is `∃ f : ℕ → Point, ∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)` — a surjection from the first `n` naturals onto the regions, not an injection. So a map with *fewer* than `n` regions also satisfies it, and the empty map satisfies `AtMostRegions 0`."
widgets:
  - type: compactness
    title: "Levels, partial maps, and picking a limit colour"
    config:
      n: 6
  - type: walkthrough
    title: "Step through compactness_extension (Finitize.lean, lines 287-392)"
    config:
      steps:
        - text: "Enumerate the plane by scaled grid points"
          lean: |-
            noncomputable def stdPoint (i : ℕ) : Point :=
              scalePoint (Denumerable.ofNat (ℕ × GPoint) i).1
                         (Denumerable.ofNat (ℕ × GPoint) i).2
          note: "Countably many points, dense in the plane: every open rectangle contains one (exists_stdPoint_mem_rect). This is the reference's std_point."
        - text: "Every region of a simple map contains one of them"
          lean: |-
            theorem exists_stdPoint_mem (hm : SimpleMap m) (hz : z ∈ cover m) :
                ∃ i, stdPoint i ∈ m z
          note: "This is the only place openness of the regions is used here: m z is open, so it contains a rectangle around z, so it contains a grid point."
          uses: [SimpleMap, IsOpenRegion]
        - text: "Level n: restrict m to the regions met by the first n grid points"
          lean: |-
            def inPmap (m : PlaneMap) (n : ℕ) : Region := {z | ∃ i < n, stdPoint i ∈ m z}

            def pmap (m : PlaneMap) (n : ℕ) : PlaneMap :=
              fun z₁ => {z₂ | z₁ ∈ inPmap m n ∧ z₂ ∈ inPmap m n ∧ z₂ ∈ m z₁}
          note: "pmap m n is a FiniteSimpleMap: plain, open, connected (the empty region is both open and connected, which is what makes the restriction work), and AtMostRegions n."
          uses: [FiniteSimpleMap, AtMostRegions]
        - text: "Colour each level, as a colour function on points"
          lean: |-
            obtain ⟨k, hcol, hnc⟩ := hfin _ (pmap_finiteSimpleMap hm n)
            obtain ⟨c, hlt, hiff⟩ := exists_colorFun hcol.plain hnc
          note: "exists_colorFun replaces the reference's at_most_regionsP: a plain map with at most nc classes is the equal-value relation of some c : Point → ℕ with values < nc. It picks c z = sInf {i | i < nc ∧ z ∈ k (f i)}."
          uses: [Coloring, AtMostRegions]
        - text: "Clamp, then take a limit colour per grid point along an ultrafilter"
          lean: |-
            set U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
            have key : ∀ i : ℕ, ∃ v, {n | col n i = v} ∈ (U : Filter ℕ)
            choose γ hγ using key
          note: "col n i = min (c n (stdPoint i)) nc takes finitely many values, so the levels split into nc+1 sets, and an ultrafilter must contain one of them. γ i is that value."
          hard: true
        - text: "Any two grid points reach their limit colours at a common level"
          lean: |-
            have pair : ∀ i j : ℕ, ∃ n, i < n ∧ j < n ∧ col n i = γ i ∧ col n j = γ j
          note: "The three sets {n | col n i = γ i}, {n | col n j = γ j} and {n | max i j < n} are all in U, so their intersection is nonempty. This is the whole force of the ultrafilter: every *pairwise* constraint holds at some single level."
          hard: true
        - text: "Colour a point by the limit colour of a grid point in its region"
          lean: |-
            refine ⟨fun z => {t | z ∈ cover m₀ ∧ t ∈ cover m₀ ∧ γ (idx z) = γ (idx t)}, …⟩
          note: "Plain by construction; consistent and adjacency-separating because each of those is a two-point condition, settled at the common level given by `pair`. AtMostRegions nc by picking one representative point per colour value."
          uses: [Coloring, ColorableWith]
quiz:
  - q: "What is the hypothesis of `fourColorTheorem_of_finite`?"
    type: choice
    choices:
      - "`FourColorTheorem` restricted to bounded maps"
      - "`FourColorTheoremFinite`: every `FiniteSimpleMap` is `ColorableWith 4`"
      - "that the plane is covered by countably many grid points"
      - "that every simple map has finitely many regions"
    answer: 1
    explain: "`theorem fourColorTheorem_of_finite (h : FourColorTheoremFinite) : FourColorTheorem`, where `def FourColorTheoremFinite : Prop := ∀ m : PlaneMap, FiniteSimpleMap m → ColorableWith 4 m` (RealPlane.lean)."
  - q: "Which property of the regions of a simple map makes the grid-point exhaustion work?"
    type: choice
    choices:
      - "connectedness: a connected region contains a grid point"
      - "openness: an open nonempty region contains an open rectangle, and every rectangle contains a scaled grid point"
      - "that there are finitely many of them"
      - "that they are bounded"
    answer: 1
    explain: "`exists_stdPoint_mem` uses `hm.isOpen z z hz` to get a rectangle inside `m z`, then `exists_stdPoint_mem_rect`. Connectedness is not used in this theorem at all — only in passing `pmap m n` off as a `FiniteSimpleMap`, where it is inherited."
  - q: "What does the ultrafilter buy that a plain limit along `atTop` would not?"
    type: choice
    choices:
      - "it makes the colouring constructive"
      - "it makes each grid point's colour eventually constant on a set of levels in the filter, so any finite set of grid points stabilises at a common level"
      - "it bounds the number of colours by 4"
      - "it proves the levels are nested"
    answer: 1
    explain: "`col n i` need not converge as `n → ∞`. But it takes at most `nc + 1` values, so `{n | col n i = v} ∈ U` for some `v` (`U.finite_biUnion_mem_iff`); and the intersection of finitely many sets in `U` is nonempty, which is the lemma `pair` in the proof."
  - q: "`AtMostRegions 4 k` holds. Can `k` have exactly two classes?"
    type: choice
    choices: ["yes", "no, it must have exactly four", "only if the map is connected"]
    answer: 0
    explain: "`AtMostRegions n m := ∃ f : ℕ → Point, ∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)`. The `f i` need not be distinct and need not be covered, so fewer than `n` classes is fine — it is an upper bound."
  - q: "True or false: the proof of `compactness_extension` is constructive."
    type: choice
    choices: ["True", "False"]
    answer: 1
    explain: "False. It opens with `classical`, uses `choose` four times, and the existence of an ultrafilter refining `Filter.atTop` needs choice. The reference's Coq proof avoided choice deliberately; upstream's implementation notes say this replaces that machinery with Mathlib's classical choice."
---

## Plain English

**Theorem.** If you can four-colour every map that has only finitely many countries, you can four-colour every map.

That is not obvious. An infinite map has infinitely many constraints, and a colouring of a bigger finite piece need not extend a colouring of a smaller one. The classical fix is a compactness argument, and here it is run with an ultrafilter.

Reading the Lean:

```lean
theorem fourColorTheorem_of_finite (h : FourColorTheoremFinite) : FourColorTheorem :=
  fun _ hm => compactness_extension h hm
```

so everything is in `compactness_extension`:

```lean
theorem compactness_extension {nc : ℕ}
    (hfin : ∀ m', FiniteSimpleMap m' → ColorableWith nc m')
    {m₀ : PlaneMap} (hm₀ : SimpleMap m₀) : ColorableWith nc m₀
```

- `nc` is arbitrary — the argument has nothing to do with the number four.
- `hfin` is the finite case, for *every* finite simple map, not just the finite pieces of `m₀`. It gets applied to the restrictions `pmap m₀ n`.
- The conclusion is [ColorableWith](#/node/ColorableWith) `nc m₀` for an arbitrary [SimpleMap](#/node/SimpleMap).

### In one breath

Scatter countably many dots over the plane, densely enough that every region contains one (possible because regions are [open](#/node/IsOpenRegion)). Level `n` of the map is the part of it covered by the first `n` dots; that has at most `n` regions, so it is a finite map and you can colour it. Now each dot has a whole sequence of colours, one per level, and the sequence need not settle down. So cheat: pick an ultrafilter on the levels and declare each dot's colour to be the one it has on a *large* set of levels. Any two dots are both "large" at some common level, so the colouring they get there is consistent and separates adjacent regions — and consistency and separation are each conditions about just two points at a time. Colour every point by the limit colour of a dot in its region, and you are done.

### Where it sits

Used exactly once, by [fourColorTheorem_of](#/node/fourColorTheorem_of):

```lean
refine fourColorTheorem_of_finite fun m hm => ?_
```

So the chain is [fourColorTheorem](#/node/fourColorTheorem) → [fourColorTheorem_of_checks](#/node/fourColorTheorem_of_checks) → `fourColorTheorem_of_unavoidability` → [fourColorTheorem_of](#/node/fourColorTheorem_of) → **here** → [discretize](#/node/discretize) and the combinatorial half.

### The one real difference from Coq

Upstream's implementation notes are worth quoting, because this is the single place where the Lean proof is weaker than the Coq one in a logically visible way:

> The reference is at pains to avoid the axiom of choice: it builds the limit colouring as the union of a chain of *lexicographically minimal* prefix colourings... Here Mathlib's classical choice is available, so the limit is obtained directly from an ultrafilter refining `Filter.atTop`, and none of that machinery is needed.

The top-level axiom list is unaffected — `Classical.choice` is one of the three axioms either way, since Mathlib's `ℝ` needs it — but if you cared about a choice-free proof, this is the step you would have to redo.
