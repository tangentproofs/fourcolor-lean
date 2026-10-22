# Contributing explainers

The site in `site/` **informalizes** a Lean proof: for each declaration it shows the formal
statement, a plain-English explanation, an optional interactive illustration, and a quiz with
an answer key. A reader can tick "I understand" on a node at any time; the quiz is optional. The node shows one of three greens: lightest for "I understand" only, middle for quiz passed only, darkest for both (the shared logic is `assets/progress.js`, identical in every tangentproofs informalization site). A node counts as
understood once the reader has also understood every project declaration its statement
mentions.

**The Lean is the ground truth.** The proof is Chris Emery's
[corun1024/4ct](https://github.com/corun1024/4ct) (MIT, Copyright (c) 2026 Chris Emery),
vendored unmodified in `4ct/` at upstream commit `3db71e0`. An explainer is correct only if it
matches the statement exactly as written in `4ct/FourColor/*.lean`: its hypotheses, the order of
its quantifiers, which of the three permutations is which, what is `∃` and what is `∀`, whether
something is a `Prop` or a `Bool`. Don't import claims from Gonthier's papers or from the 4ct
README that the Lean doesn't make. If you aren't sure, say so under `caveats`.

Nothing on this site is endorsed by Chris Emery, and nothing on it is evidence for the theorem.
See [`#/trust`](https://tangentproofs.github.io/fourcolor-lean/#/trust) for what was actually
checked and where.

Humans and AI agents follow the same process, described below.

## What to work on

- `site/dist/data/needs-explainer.json` (published as `data/needs-explainer.json` on the site)
  lists every declaration reachable from `fourColorTheorem` that has no explainer yet, closest
  to the theorem first, with its *meaning dependencies*.
- Prefer nodes whose `meaningDeps` are already explained. A reader can't mark a node understood
  until everything it mentions is explained and understood.
- Each stub page on the site has a ready-to-paste **agent prompt** with the statement, the
  source link, and the dependencies.
- Good places to start: `FourColorTheorem`, `SimpleMap`, `Adjacent`, `Coloring`,
  `ColorableWith`, `Hypermap`, `Hypermap.genus`, `Hypermap.Coloring`, `Color`.

## Add or patch a node

One file per declaration: `site/nodes/<id>.md`, where `<id>` is the declaration name without
the `FourColor.` prefix (for example `Hypermap.Planar.md`, `SimpleMap.md`, or
`fourColorTheorem.md`). Look up ids in `site/data/decls.json`.

```markdown
---
id: Hypermap.genus                    # = file name, must exist in data/decls.json
title: "Genus: how many holes the surface needs"   # ≤ 80 chars
summary: "One sentence. Markdown allowed; Lean in `backticks`."
review: draft                         # 'human-reviewed' only after a person checked it against the Lean
authors: [your-handle]                # agents: name the agent and the human who asked, e.g. "claude (for @tangentstorm)"
caveats:                              # optional, but use it whenever English is looser than the Lean
  - "Where the explanation simplifies, or what you're unsure of."
widgets:                              # optional; see the table below
  - type: hypermap
    title: "The tetrahedron: 2·1 + 12 = 6 + 4 + 4, genus 0"
    config: { preset: tetrahedron, show: [cycles, euler, planar] }
quiz:                                 # 3–6 questions; ALL must be answered correctly to pass
  - q: "What is `genus` of a hypermap with one component, 12 darts and 6+4+4 orbits?"
    type: number                      # choice | number | text
    answer: 0                         # choice: 0-based index · number: a number · text: list of accepted strings
    explain: "Why, pointing at the Lean. Shown after the reader answers."
---

## Plain English

The explanation. Markdown, tables and inline HTML are fine. Link to other nodes as
[genus](#/node/Hypermap.genus).
```

The schema is `site/schema/node.schema.json`. `site/tools/build_site.mjs` also checks:

- the `id` matches the file name and is a real declaration;
- every `choice` answer is a valid index, `number` answers are numbers, and `text` answers are
  lists;
- the body has a `## Plain English` heading;
- it warns when one of the node's meaning dependencies has no explainer yet.

Some declarations have `"extracted": false` in `decls.json`: their rows were read from the
source because their module was not compiled when the graph was built, and their pages say so.
`reducible_all` additionally has `"generated": true` — its module is produced by
`scripts/gen_certificates.sh` and is not committed upstream. If you write one of those nodes,
read the source file; the dependency lists are hand-made and may be incomplete.

### Writing good quiz questions

A quiz exists to show that the reader understands the **formal statement**, not the surrounding
story. Good questions:

- test the hypotheses (what is assumed? which hypothesis does the proof actually need?);
- test quantifier order, and which way an implication goes;
- test edge cases the definition decides (the empty hypermap, a map with no darts, a region that
  is empty, `AtMostRegions 0`);
- compute a small instance (the genus of a given hypermap, the trace of a given ring colouring,
  how many colours a given map needs);
- use true/false for common misreadings ("regions that touch at a corner are adjacent",
  "`Planar` is defined by the Jordan curve property", "`decide +kernel` compiles the
  computation").

Every `explain` should point at the Lean that makes the answer right.

## Widgets

Widgets are how a reader gets hands-on with a definition. They all run in the browser with no
external dependencies, and **every demonstration is an illustration**: each prints a line saying
so. (`outline` and `walkthrough` are the exceptions: they demonstrate nothing, they just lay out
the proof's own steps with links.) A widget is never evidence for the theorem. Where a demo can
only check finitely much — one grid map, rings up to size 7, a brute-force search — say so under
`caveats`.

| type | what it shows | config keys |
|---|---|---|
| `map-color` | a grid map you colour by hand or by search: which regions are `Adjacent`, which only touch where three or more regions meet (and so are not), which are disconnected, and how many colours it needs | `preset`, `colors` (default 4), `editable` (default true), `show`: any of `adjacency`, `solve`, `corners`, `connected` |
| `region-lab` | `IsOpenRegion`, `regionClosure`, `IsConnectedRegion`, `border` and `notCorner` on a region built from a few lines, with the witness point when openness fails | `region`, `show`: any of `open`, `closure`, `connected`, `border`, `corner` |
| `hypermap` | a hypermap's three permutations in cycle notation, the `node * face * edge = 1` check, the Euler table and `genus`, `Planar`/`Plain`/`Cubic`/`Bridgeless`/`Connected`, and a `Coloring` search | `preset`, `show`: any of `cycles`, `relation`, `euler`, `planar`, `plain`, `cubic`, `coloring`, `connected` |
| `kempe` | Tait's correspondence (edge colour = sum of the two face colours) on a cubic map, the Kempe chains of a colour pair, and a swap you can apply | `preset`, `mode`: `edges` (default) or `faces` |
| `reducible` | a configuration's ring traces: which extend inwards, the chromograms of a trace, the Kempe closure loop, and the D-reducibility verdict | `config` |
| `discharge` | a triangulation of the sphere with charge `6 − degree` per vertex, the total pinned at 12 by Euler, and an illustrative transfer rule | `preset`, `rule`: `simple` or `none` |
| `trace-bits` | a ring colouring, its `trace`, `untrace` back again, the base-3 index, and the 3^(n−1) bits one trace *set* occupies | `n` (ring size 2–7, default 4) |
| `compactness` | the chain `pmap m n` of finite restrictions of a map, a fresh colouring of each level, and the limit picked by pigeonhole | `n` (levels, default 6), `preset` (which grid map) |
| `outline` | a vertical proof outline with links | `steps: [{text, link?, note?, hard?}]` |
| `walkthrough` | a proof outline you step through, with the Lean of each step and links to the nodes it uses | `steps: [{text, lean?, note?, link?, uses?, hard?}]` |

Presets, by widget:

| widget | presets |
|---|---|
| `map-color` | `checkerboard` (four squares meeting at one point: the diagonal pairs are not adjacent, two colours suffice), `nonvacuity` (the four pairwise adjacent regions of `FourColor/Nonvacuity.lean`: needs four), `wheel5` (a hub ringed by five: needs four), `ring` (six regions around an uncovered hole: needs two), `islands` (one region in two pieces, and then these five regions need five colours), `blank` (an empty editable grid) |
| `region-lab` | `open-square`, `closed-square`, `half-open-square`, `punctured-square`, `two-squares`, `touching-squares`, `four-quadrants` |
| `hypermap` | `triangle`, `square-2faces`, `tetrahedron`, `cube`, `torus` (genus 1), `custom` (editable cycle notation) |
| `kempe` | `tetrahedron`, `cube`, `prism5`, `dodecahedron` |
| `reducible` | `birkhoff-diamond` (ring 6, D-reducible), `triangle-ring` (ring 4, reducible), `nonreducible-toy` (a lone pentagon inside a ring of five: *not* reducible) |
| `discharge` | `icosahedron`, `pentakis`, `random` |

New widget types go in `site/assets/widgets-interactive.js` (export them from `INTERACTIVE`,
which `widgets.js` merges into `REGISTRY`) **and** the `enum` in `site/schema/node.schema.json`;
a test asserts that those two lists agree.

Put the logic a widget shows in one of the modules that mirror the Lean, not in the widget
itself, and test it:

| module | mirrors |
|---|---|
| `site/assets/traces.js` | `Color.lean`: the Klein four-group `Color`, `EdgePerm`, `partialTrace`/`completeTrace`/`trace`/`untrace`, `normTail`/`evenTrace`/`evenNormTail`; and `Bulk/{Digits,Flip,Index}.lean`: `digit`, `colourOfDigit`, `digitOfColour`, `partialOf`, `traceOf`, `indexOf` |
| `site/assets/hypermap.js` | `Hypermap.lean`: the `Hypermap` structure and its one identity, `cycleCount`, `GLink`, `compCount`, `Connected`, `EulerLhs`/`EulerRhs`/`genus`/`Planar`, `dual`; `Geometry.lean`: `Plain`, `Cubic`, `arity`, `Bridgeless`, `Pentagonal`, `cubic_Euler`; `Coloring.lean`: `Hypermap.Coloring`, `FourColorable`, `GraphColoring` |
| `site/assets/planemap.js` | `RealPlane.lean`, in two decidable models: grid maps (regions as cell sets, `Adjacent` as a common border point lying in at most two region closures — a shared segment, or a bare lattice point with no third region on it — plus corners and `ColorableWith`) and regions that are unions of cells of a line arrangement (`IsOpenRegion`, `regionClosure`, `IsConnectedRegion`, `border`, `notCorner`) |
| `site/assets/kempe.js` | Tait's correspondence and Kempe chains over `Color`, on cubic maps; the colour sums are `Color.lean`'s `trace` |
| `site/assets/reduce.js` | `Chromogram.lean`: `GramSymbol`, `matchStep`, `matchg`, `matchpg`, `balanced`, `KempeClosed`, `KempeCoclosure`; plus the shape of the check in `CfReducible.lean` |
| `site/assets/discharge.js` | `Discharge.lean`, in the dual picture: charge `6 − degree` on the vertices of a triangulation, total 12, where the Lean uses `60 − 10·arity` on faces with total 120 |
| `site/assets/compactness.js` | `Finitize.lean`: `stdPoint`, `inPmap`, `pmap`, and the limit colouring that `compactness_extension` takes with an ultrafilter |
| `site/assets/layout.js` | nothing in the Lean: oriented face lists for the polyhedra, and a barycentric embedding used only for drawing |
| `site/assets/dom.js` | nothing in the Lean: shared element helpers and the stepper control |

Tests live in `site/tools/test_widgets.mjs` and run under `npm test`. Assert against the Lean
statement, not against the widget's output — for example: that every hypermap preset satisfies
`node (face (edge x)) = x` and that any two of the three permutations force the third; that
`genus` is 0 on the planar presets and 1 on the torus; that `untrace c₀ (trace l) = l`; that
`indexOf ∘ traceOf` is the identity on the whole index space; that Tait's sums are a proper
3-edge-colouring and that a Kempe swap keeps them proper; that the set the Kempe closure loop
returns really is `KempeClosed`; that the total charge of a triangulation of the sphere is 12.

## Check locally

```sh
cd site
npm ci
npm test              # widget-logic tests, then the node schema and cross-checks
npm run serve         # builds site/dist and serves it on http://localhost:8765
```

Widgets must work at 390 px wide with no horizontal overflow — check one on a narrow window
before opening a PR. CI runs the same checks on every PR that touches `site/`, and deploys to
GitHub Pages on every push to `main`.

## Regenerating the declaration graph

`site/data/decls.json` comes from the compiled Lean, so it only needs regenerating when the
vendored proof changes.

**Do not run a plain `lake build` or `4ct/build.sh` for this.** Those build all 821 modules —
7.5 core-hours of kernel work, with `FourColor.Bulk.Cfg.Hyb218B` peaking at 20,547 MB of RAM
(`4ct/scripts/module_cost.tsv`), so you want well over 20 GB free and a machine you can leave
alone. The extractor only needs the import closure of `FourColor.Main` (60 modules, essentially
all of the mathematics and almost none of the computation) plus `FourColor.RealPlaneMathlib`,
61 in all, so build those roots alone:

```sh
cd 4ct
lake exe cache get                      # Mathlib from the build cache
lake build FourColor.Main               # the mathematics layer only; add FourColor.RealPlaneMathlib
lake env lean ../site/tools/ExtractDecls.lean   # writes site/data/decls.raw.json (minutes; several GB of RAM)
cd ..
python3 site/tools/build_decls.py       # writes site/data/decls.json
```

`FourColor.Complete`, `FourColor.Reduce.*`, `FourColor.Bulk.Cfg.*`, `FourColor.Mask.*` and
`FourColor.Nonvacuity` are deliberately **not** built this way; their rows in `decls.json` were
added by hand from the source and are marked `"extracted": false`. If you rebuild the graph,
preserve them (`build_decls.py` adds them) or the pages for `fourColorTheorem` and the
`exclude5`…`exclude11` checks will disappear.

`ExtractDecls.lean` records, for each declaration, the project constants used in its **type** and
in its **value**. `build_decls.py` turns those into:

- `meaningDeps`: what you must understand to understand the declaration. For a theorem that's
  the constants in its statement. For a definition it's the statement plus the body, because the
  body is what it means.
- `proofDeps`: the extra constants a theorem's proof uses.

Generated helpers (recursors, `match_` / `proof_` auxiliaries, equation lemmas) are folded into
the declaration they belong to.

## Discussion

Each node page has a comment thread (giscus, backed by GitHub Discussions in this repo, one
discussion per node titled `node: <id>`, in the **Announcements** category). Use it for questions
and disagreements. Use PRs for changes to the text or the quiz key.
