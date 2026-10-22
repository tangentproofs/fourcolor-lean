---
id: Color
title: "Color: the four colours as the Klein four-group"
summary: "`Color` is an inductive type with four constructors `c0 c1 c2 c3`, given an `AddCommGroup` instance in which addition is bitwise xor of two bits and every element is its own inverse."
review: draft
authors: ["claude (for @tangentstorm)"]
caveats:
  - "The group structure is not decoration: the whole reducibility engine is built on it. An *edge trace* is the list of sums of adjacent face colours, and Kempe chain surgery is expressed as colour-permutation and addition identities. Giving `Color` an `AddCommGroup` instance is what lets Mathlib's `List.sum`, `add_comm` and friends replace Coq's hand-rolled `addc`/`addcA`/`addcC` lemmas."
  - "`c0` is the group zero, so colour `c0` is not special *as a colour* but is special as an element: `Color.add` has `c0` as its unit. A trace entry of `0` means two adjacent faces share a colour, which is why `ProperTrace` demands the head be nonzero."
  - "`Color` is four constructors, full stop. The number four in the theorem comes from `ColorableWith 4` in [the statement](#/node/fourColorTheorem) (which counts colour classes of a plane map, not elements of `Color`); the two meet in [discretize](#/node/discretize), which maps `Color` to `Fin 4` via `natOfColor`."
  - "`EdgePerm` is the group of the six permutations of `{c1, c2, c3}`, acting on `Color` by additive automorphisms (`toAddEquiv`). The claim that these are *all* the additive automorphisms fixing nothing extra is `apply_ofFun_of_injective`: every injective colour map fixing `c0` is an `EdgePerm`."
  - "The Tait-style 3-edge-colouring picture in the widget is standard graph theory. The Lean does not contain a Tait equivalence theorem; traces are its substitute, and the widget is an illustration."
widgets:
  - type: kempe
    title: "Klein-group edge colours on a cubic map, and a Kempe flip"
    config:
      preset: tetrahedron
      mode: edges
  - type: trace-bits
    title: "The traces of a ring, as one number"
    config:
      n: 4
quiz:
  - q: "How many constructors does `Color` have, and which is the group zero?"
    type: choice
    choices:
      - "four: `c0 c1 c2 c3`, with `c0` the zero"
      - "four: `c0 c1 c2 c3`, with `c1` the zero"
      - "three plus a `none` case"
      - "four, with no distinguished element"
    answer: 0
    explain: "`inductive Color | c0 | c1 | c2 | c3` (Color.lean, lines 38-41), with docstring *`c0` is the zero of the Klein four-group structure*, and `instance : AddCommGroup Color where add := Color.add; zero := c0; neg := id; …`."
  - q: "What is `Color.c1 + Color.c2`?"
    type: choice
    choices: ["`c0`", "`c1`", "`c2`", "`c3`"]
    answer: 3
    explain: "From the table in `Color.add`: `| c1, c2 => c3`. Addition is bitwise xor of the two-bit representations (`lo`, `hi`, `ofBits`, `bitsEquiv`): `c1 = 01`, `c2 = 10`, so the xor is `11 = c3`. Checked by `decide`."
  - q: "What is `c + c` for a colour `c`?"
    type: choice
    choices: ["`c`", "`0`", "it depends on `c`", "undefined"]
    answer: 1
    explain: "`@[simp] theorem add_self (c : Color) : c + c = 0` — every element is its own inverse, which is why the instance can take `neg := id`. This is the defining feature of the Klein four-group `(ℤ/2)²`."
  - q: "`c + d = 0` holds exactly when…?"
    type: choice
    choices: ["`c = 0`", "`d = 0`", "`c = d`", "never"]
    answer: 2
    explain: "`theorem add_eq_zero_iff : ∀ {c d : Color}, c + d = 0 ↔ c = d := by decide`. In trace terms: a trace entry is zero exactly when the two adjacent faces have the same colour, which a genuine colouring never allows."
  - q: "`trace` of a colouring of a ring is defined how?"
    type: choice
    choices:
      - "the list of colours themselves"
      - "the pairwise sums of cyclically adjacent colours — `zipWith (+) l (l.rotate 1)` in upstream's shape"
      - "the product of the colours"
      - "the number of distinct colours used"
    answer: 1
    explain: "`partialTrace` takes successive sums along a list, `completeTrace` appends the closing colour `et.sum`, and `trace` is the cyclic version. Upstream's README maps Coq's `trace` to `zipWith (+) l (l.rotate 1)` plus Mathlib's rotate/reverse API. `untrace c₀` recovers a colouring from its trace given a starting colour."
  - q: "`EdgePerm` is a group of how many elements, and what does it fix?"
    type: choice
    choices:
      - "six, the permutations of the three nonzero colours; each fixes `c0`"
      - "twenty-four, all permutations of `Color`"
      - "four, the translations of the group"
      - "three, the nonzero colours"
    answer: 0
    explain: "`/-- The six permutations of the three nonzero colours. `eIJK` sends `c1 ↦ cI`, `c2 ↦ cJ`, `c3 ↦ cK`. -/`, with `instance : Group EdgePerm` and `def toAddEquiv (g : EdgePerm) : Color ≃+ Color`. Each is an additive automorphism, hence fixes the zero `c0`."
---

## Plain English

Four colours, and they form a group.

```lean
/-- The four colours.  `c0` is the zero of the Klein four-group structure. -/
inductive Color
  | c0 | c1 | c2 | c3
  deriving DecidableEq, Repr, Inhabited

/-- Colour addition: bitwise `xor` of the two-bit representations. -/
protected def Color.add : Color → Color → Color
  | c0, c => c
  | c, c0 => c
  | c1, c1 => c0 | c1, c2 => c3 | c1, c3 => c2
  | c2, c1 => c3 | c2, c2 => c0 | c2, c3 => c1
  | c3, c1 => c2 | c3, c2 => c1 | c3, c3 => c0
```

Write the colours as two bits: `c0 = 00`, `c1 = 01`, `c2 = 10`, `c3 = 11` (`Color.lo`, `Color.hi`, `Color.bitsEquiv`). Then addition is bitwise xor. Consequences, all proved `by decide`:

- `c + c = 0` for every `c` (`add_self`) — so the instance takes `neg := id`, and `neg_eq : -c = c`.
- `c + d = 0 ↔ c = d`.
- The group is `(ℤ/2)²`, the **Klein four-group**.

### In one breath

Numbers are a terrible way to write colours, because you can't *add* colours — red plus green isn't a colour. But with exactly four of them you can: label them `00`, `01`, `10`, `11`, and add by flipping bits independently. Then "these two countries are the same colour" becomes "their sum is zero", and "swap two colours everywhere along a chain" becomes "add a fixed value along the chain". The entire Kempe-chain argument, which is the engine of every reducibility proof since 1879, turns into arithmetic in a four-element group. That is why upstream gives `Color` an `AddCommGroup` instance in the first forty lines of the file and never looks back.

### Traces: the object the certificates actually manipulate

A colouring of a *ring* of faces is a list of colours. Its **trace** is the list of sums of cyclically adjacent entries:

```lean
def partialTrace : List Color → List Color      -- successive sums
def completeTrace (et : List Color) : List Color := et ++ [et.sum]
def trace : List Color → List Color             -- the cyclic version
def untrace (c₀ : Color) : List Color → List Color
```

Traces are the right object because they are invariant under the colour permutations (`EdgePerm`) — a Kempe flip changes the colouring but is visible in the trace in a controlled way. The sum of a full cyclic trace is `0`, every entry of a proper trace is nonzero, and `normTail`/`evenTail`/`evenNormTail` put a trace in canonical form: rotate so the head is `c1`, drop it, and swap `c2`/`c3` if needed so that `c2` comes first. That canonical form is what the reducibility certificates compare.

This is where upstream's engine starts: the traces of a ring of size `n` number `3^(n-1)`, and a *set* of them is packed as a single natural number with `3^(n-1)` bits, so a Kempe flip becomes a shift-and-mask on a multi-megabit `Nat` literal. See [theConfigs](#/node/theConfigs) and [CfReducible](#/node/CfReducible).

### Where it sits

`Color` is `usedBy` 571 declarations — essentially the entire reducibility half. The immediate consumers:

- [Hypermap.FourColorable](#/node/Hypermap.FourColorable): `∃ k : D → Color, G.Coloring k`.
- `Hypermap.RingTrace`, `Hypermap.CcRingTrace`: colourings read along a ring, as traces.
- `KempeClosed` / `KempeCoclosure` in `Chromogram.lean`, which is the precise statement of "fixable by Kempe flips" that [CfReducible](#/node/CfReducible) asserts.
- [discretize](#/node/discretize), which converts a `Color` to one of four natural numbers (`natOfColor`) to meet the plane statement's `AtMostRegions 4`.
