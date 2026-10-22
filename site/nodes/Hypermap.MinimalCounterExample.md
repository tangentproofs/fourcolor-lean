---
id: Hypermap.MinimalCounterExample
title: "Minimal counter-example"
summary: "A planar, bridgeless, plain, precubic hypermap that is not four-colourable, every strictly smaller such hypermap being four-colourable."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "Minimality is by **dart count**, `Nat.card E' < Nat.card E`, and only among hypermaps that are themselves planar bridgeless plain precubic. A smaller hypermap failing one of those four conditions says nothing."
  - "The minimality field quantifies over dart types `E'` in the *same universe* `v` as `E`. That is a real restriction in principle; in the development every use is at `Type` (universe 0), where it is harmless. The induction in `Combinatorial.lean` is likewise single-universe for this reason."
  - "The structure asks for **precubic** (every node has at most three darts), not cubic. That a minimal counter-example is in fact *cubic* is a theorem, `MinimalCounterExample.cubic`, by two Walkup transforms; likewise *connected* and *pentagonal* (`MinimalCounterExample.pentagonal`, from `Birkhoff.lean`). Upstream's docstring flags exactly this."
  - "The whole point of this definition is that it is *contradictory* — [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample) proves nothing satisfies it. So every theorem with `MinimalCounterExample` as a hypothesis is, after the fact, about the empty case. They are not vacuous reasoning: they are what *produces* the contradiction."
widgets:
  - type: outline
    title: "The three fields, and what gets derived from them"
    config:
      steps:
        - text: "base : H.PlanarBridgelessPlainPrecubic"
          link: Hypermap.Planar
          note: "Unfolds to: planar (genus 0), bridgeless (no face contains both ends of an edge), plain (edge is a fixed-point-free involution), precubic (every node orbit has at most 3 darts)."
        - text: "noncolorable : ¬ H.FourColorable"
          link: Hypermap.FourColorable
          note: "No k : D → Color is constant on faces and different across edges."
        - text: "minimal : every smaller planar bridgeless plain precubic hypermap IS four-colourable"
          note: "∀ {E'} [Finite E'] (H' : Hypermap E'), H'.PlanarBridgelessPlainPrecubic → Nat.card E' < Nat.card E → H'.FourColorable"
          hard: true
        - text: "Derived: cubic — every node has exactly three darts (MinimalCounterExample.cubic)"
          note: "A node of two darts x, n = node x can be deleted by two Walkup transforms; the result is smaller and still planar bridgeless plain precubic, hence colourable, and its colouring extends back — contradiction."
          hard: true
        - text: "Derived: connected (MinimalCounterExample.connected)"
          note: "A disconnected counter-example would have a strictly smaller component that is itself a counter-example."
        - text: "Derived: pentagonal — every face has at least five sides (MinimalCounterExample.pentagonal)"
          note: "From Birkhoff.lean: faces of arity 2, 3 or 4 give reducible rings. This is the lower bound 5 on the hub arity in the discharge argument."
          hard: true
        - text: "Also: mirror (MinimalCounterExample.mirror) — reflections are minimal counter-examples too"
          note: "Used for symmetry arguments and for matching configurations in flipped orientation."
quiz:
  - q: "`MinimalCounterExample` has three fields. Which of these is *not* one of them?"
    type: choice
    choices:
      - "`base : H.PlanarBridgelessPlainPrecubic`"
      - "`noncolorable : ¬ H.FourColorable`"
      - "`cubic : H.Cubic`"
      - "`minimal : ∀ {E'} [Finite E'] (H' : Hypermap E'), H'.PlanarBridgelessPlainPrecubic → Nat.card E' < Nat.card E → H'.FourColorable`"
    answer: 2
    explain: "Cubicity is a *theorem*, `MinimalCounterExample.cubic` (Coloring.lean, line 449), not a field. The structure asks only for `Precubic` — every node orbit has at most three darts — and upstream's docstring says *Such a map is in fact cubic, connected and pentagonal; the first of these is proved below.*"
  - q: "Minimality compares what quantity?"
    type: choice
    choices:
      - "the number of faces"
      - "`Nat.card E'`, the number of darts"
      - "the genus"
      - "the maximum arity"
    answer: 1
    explain: "`Nat.card E' < Nat.card E`. The induction in `Combinatorial.lean` (`colorable_of_card_le`) is on a bound for that same quantity, which is what makes the two fit together."
  - q: "Does minimality say that every smaller *hypermap* is four-colourable?"
    type: choice
    choices:
      - "yes, every smaller hypermap whatsoever"
      - "no, only every smaller hypermap that is itself planar, bridgeless, plain and precubic"
      - "no, only every smaller *planar* hypermap"
      - "no, only the maps obtained by deleting one dart"
    answer: 1
    explain: "The hypothesis `H'.PlanarBridgelessPlainPrecubic` is required before `H'.FourColorable` is concluded. Smaller maps outside that class — a smaller map with a bridge, say — need not be colourable, and indeed a one-dart map is not."
  - q: "`PlanarBridgelessPlainPrecubic` unpacks to four conditions. Which is `Precubic`?"
    type: choice
    choices:
      - "`∀ x, G.arity x ≤ 3`"
      - "`∀ x, Function.minimalPeriod G.node x ≤ 3`"
      - "`∀ x, G.edge (G.edge x) = x`"
      - "`∀ x, G.node (G.node (G.node x)) = x`"
    answer: 1
    explain: "`def Precubic : Prop := ∀ x : D, Function.minimalPeriod G.node x ≤ 3` (Geometry.lean, line 838). The third option is `Plain.edge_edge`; the fourth is half of `Cubic` (`CubicOn.node_node_node`), which is stronger."
  - q: "Why is this definition useful if nothing satisfies it?"
    type: choice
    choices:
      - "it is not useful; it is dead code"
      - "it packages the hypotheses from which a contradiction is derived, and the induction in `Combinatorial.lean` reduces the whole theorem to refuting it"
      - "it is used to construct counter-examples on the torus"
      - "it makes four-colourability decidable"
    answer: 1
    explain: "`colorable_of_card_le` shows that a smallest uncolourable planar bridgeless plain precubic map *would be* a `MinimalCounterExample`; [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample) refutes that; the result is the combinatorial four colour theorem. Everything in `Birkhoff.lean`, `Embed.lean`, `Discharge.lean` and `Present*.lean` is a theorem *about* minimal counter-examples."
  - q: "True or false: `MinimalCounterExample.mirror` says the mirror image of a minimal counter-example is again one."
    type: choice
    choices: ["True", "False"]
    answer: 0
    explain: "True: `theorem MinimalCounterExample.mirror (h : G.MinimalCounterExample) : G.mirror.MinimalCounterExample`, built from `planar_mirror`, `bridgeless_mirror`, `plain_mirror`, `precubic_mirror` and `FourColorable.of_mirror`. It is used so a configuration need only be matched in one orientation when its `sym` flag is false — see [theConfigs](#/node/theConfigs)."
---

## Plain English

```lean
structure MinimalCounterExample {E : Type v} [Finite E] (H : Hypermap E) : Prop where
  base : H.PlanarBridgelessPlainPrecubic
  noncolorable : ¬ H.FourColorable
  minimal : ∀ {E' : Type v} [Finite E'] (H' : Hypermap E'),
    H'.PlanarBridgelessPlainPrecubic → Nat.card E' < Nat.card E → H'.FourColorable
```

Three fields:

1. `base` — the map is *geometrically respectable*: [planar](#/node/Hypermap.Planar) (genus 0), bridgeless (no face contains both ends of an edge), plain (`edge` is a fixed-point-free involution, so every edge has exactly two darts), and precubic (every vertex has at most three darts).
2. `noncolorable` — it is a counter-example: no [four-colouring](#/node/Hypermap.FourColorable) exists.
3. `minimal` — and it is the *smallest* one: every hypermap satisfying `base` with strictly fewer darts is four-colourable.

### In one breath

Pretend the four colour theorem is false. Among all the maps that break it, there must be one with the fewest little arrows — and we may as well assume it's tidy: flat, no self-loops folded over an edge, every edge with exactly two sides, every corner with at most three edges. That map is a *minimal counter-example*. The whole second half of the proof is a list of things such a map would have to be — cubic, connected, every country with at least five sides, some country in credit after the charge-passing — until the list becomes self-contradictory. Then there is no smallest counter-example, so there is no counter-example.

### What gets derived

The structure deliberately assumes less than is true, and the extra properties are earned:

| derived | where | how |
|---|---|---|
| `H.Cubic` | `Coloring.lean:449` | a node of two darts is removable by two Walkup transforms |
| `H.Connected` | `Patch.lean:1687` | a smaller component would itself be a counter-example |
| `H.Pentagonal` (`∀ x, 4 < arity x`) | `Birkhoff.lean:2164` | faces of arity 2, 3, 4 give reducible rings |
| `H.mirror.MinimalCounterExample` | `Coloring.lean` | all four base conditions and colourability are mirror-invariant |

Those three — cubic, connected, pentagonal — are exactly the hypotheses of the discharging argument. `Hypermap.posz_dscore` needs `PlanarPlainCubicConnected`; the arity lower bound 5 is `Pentagonal`. See [Hypermap.not_minimalCounterExample](#/node/Hypermap.not_minimalCounterExample).

### Where it sits

Both halves of the proof meet on this definition.

- Going **up**: `colorable_of_card_le` in `Combinatorial.lean` shows that refuting `MinimalCounterExample` for all hypermaps gives four-colourability for all planar bridgeless ones, hence (with [discretize](#/node/discretize) and [compactness](#/node/fourColorTheorem_of_finite)) the plane theorem. See [fourColorTheorem_of](#/node/fourColorTheorem_of).
- Going **down**: it is the hypothesis of `ValidHub`, of `RedpartSound`, of [Hypermap.dscore1_le_five](#/node/Hypermap.dscore1_le_five), of `not_embed_reducible`, and of all 33 declarations that mention it.

`ValidHub G x` is worth noting here: it bundles `mce : G.MinimalCounterExample`, `pentagonal : G.Pentagonal` and `pos : 0 < G.dscore x`. Upstream's comment explains why pentagonality travels with the hub rather than being looked up: Coq's `valid_hub` had only the first and third fields, and pentagonality was imported from `birkhoff.v` — which upstream has now ported, so the field is redundant but kept.
