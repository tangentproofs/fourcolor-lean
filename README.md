# fourcolor-lean: the Four Colour Theorem in Lean, read back into English

This repository now hosts an **informalization** of
[**Chris Emery's complete Lean 4 proof of the Four Colour Theorem**](https://github.com/corun1024/4ct)
(corun1024/4ct, MIT licence). An informalization is formalization run backwards: the
Lean proof is finished and checks, and the job here is to turn it back into plain
English that a reader can check against the formal statements.

- **The proof is Chris Emery's**, vendored unmodified in [`4ct/`](4ct/) at upstream
  commit [`3db71e0`](https://github.com/corun1024/4ct/commit/3db71e0a786a1f19be04c5266fe3d06fed216885)
  with its [`LICENSE`](4ct/LICENSE) (see [`4ct/VENDORED.md`](4ct/VENDORED.md)). It follows
  Georges Gonthier and Benjamin Werner's Coq proof
  ([rocq-community/fourcolor](https://github.com/rocq-community/fourcolor), CeCILL-B) and is built
  on [Mathlib](https://github.com/leanprover-community/mathlib4). Upstream discloses heavy AI
  authorship and asks readers not to take the theorem on anyone's authority: read the statement
  and run the checker. Please send issues with the proof itself upstream.
- **The site** in [`site/`](site/) is published at <https://tangentproofs.github.io/fourcolor-lean/>.
  For each declaration on the spine of the proof it shows the verbatim Lean statement, a
  plain-English reading, interactive illustrations, a quiz with an answer key, a reader
  sign-off, and a discussion thread. A proof graph tracks which statements you have understood.
  The explanations are community-written (largely by AI agents, reviewed against the Lean) and
  may be wrong. The Lean is the ground truth. Contributions from humans and agents: see
  [CONTRIBUTING.md](CONTRIBUTING.md).

## The theorem

```lean
-- 4ct/FourColor/RealPlane.lean
def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m

-- 4ct/FourColor/Complete.lean
theorem fourColorTheorem : FourColorTheorem :=
  fourColorTheorem_of_checks reducibility
    exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11
```

Every simple map of the real plane (regions open and connected) can be coloured with four
colours so that regions sharing a border point that is not a corner get different colours.

## Building the proof

`4ct/` is a self-contained Lake project with its own toolchain (`leanprover/lean4:v4.34.0-rc2`).
Build it as upstream documents, from that directory:

```shell
cd 4ct
./build.sh
```

Upstream's figures: about 7.5 core-hours of kernel work (40 minutes on a 64-thread machine
with 94 GB). One certificate module, `FourColor.Bulk.Cfg.Hyb218B`, peaks at 20.5 GB of RAM
(`4ct/scripts/module_cost.tsv`), so a full build needs well over 20 GB. A plain `lake build`
rebuilds everything too; see 4ct/README.md. Building only the mathematics
(`FourColor.Main` and `FourColor.RealPlaneMathlib`, 61 modules, a few minutes) is enough to
regenerate the site's declaration graph; see CONTRIBUTING.md.

## Layout

```
4ct/            Chris Emery's Lean 4 proof, vendored unmodified (MIT)
site/           the informalization site (static; GitHub Pages via .github/workflows/site.yml)
CONTRIBUTING.md how to write or fix an explainer node
FourColor/, Challenge.lean, Solution.lean, Main.lean, lakefile.toml, blueprint/, rocq/
                our old, incomplete port (below), kept for the record
```

The old port's Lake project stays at the repository root and is untouched; `4ct/` is a separate
Lake project, so the two never build together.

## The old port (superseded)

> **Superseded.** This was Michal Wallace's earlier, AI-driven attempt to port the Rocq proof to
> Lean 4. It was abandoned incomplete (12 `sorry`s open) when
> [corun1024/4ct](https://github.com/corun1024/4ct) appeared. If you are here for a Lean 4
> four-colour theorem, use `4ct/` (or upstream). What follows is the old README, unchanged
> except for heading levels.

Lean 4 port of Georges Gonthier et al.'s formal Four Color Theorem proof, translated from Rocq/Coq. Upstream Rocq source: <https://github.com/rocq-community/fourcolor>. Background paper: ["A computer-checked proof of the Four Colour Theorem" (Gonthier)](https://www.cse.chalmers.se/~abela/lehre/WS05-06/CAFR/4colproof.pdf).

### Progress

```
Overall port progress
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
Core infrastructure    ███████████████████░  ~96%  projections/aliases across all modules
fcardFace_cube         ███████████░░░░░░░░░  ~55%  cubeFace/Edge/Node @[simp] lemmas added
walkupE_euler_compon.  ███░░░░░░░░░░░░░░░░░  ~15%  clean helpers; main theorem stalled
jordan_walkupE         ██░░░░░░░░░░░░░░░░░░  ~10%  blocked on walkupE_euler_components
jordan_planar          ██░░░░░░░░░░░░░░░░░░  ~10%
planar_jordan          ██░░░░░░░░░░░░░░░░░░  ~10%
Configurations (4)     █░░░░░░░░░░░░░░░░░░░  ~5%   30k Coq lines — moonshot
unavoidability         █░░░░░░░░░░░░░░░░░░░  ~5%   ~5k Coq lines
discretize_to_hypermap █░░░░░░░░░░░░░░░░░░░  ~5%   needs gridmap/matte port
compactness_extension  █░░░░░░░░░░░░░░░░░░░  ~5%   needs pmap/prefix_coloring
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
Lines of Lean          ██████████░░░░░░░░░░  ~10% of Coq's 45k (~4.7k)
Sorry count            ████████████████████  12 / 12 still open
Definitional gaps      ░░░░░░░░░░░░░░░░░░░░  0 / 2 remaining (both fixed ✓)
Heavy automation       ███████████████░░░░░  ~75% replaced with explicit tactics
```

### Approach

This port aims to be a **complete proof**, mirroring the structure of the Rocq formalization file-for-file (see [`FourColor/README.md`](FourColor/README.md) for the architecture). The work runs as an autonomous loop:

1. **Audit.** Scan the port for open `sorry`s, definition gaps, and heavyweight automation (`aesop`, `grind`, `exact?`), cross-referenced against the upstream Rocq source in `rocq/fourcolor/`.
2. **Delegate.** Break work into narrow, self-contained lemmas and submit them to [Aristotle](https://aristotle.harmonic.fun) in parallel batches of 2–3 jobs (bigger theorems get decomposed into helper bundles rather than attempted whole).
3. **Review.** When jobs return, diff the patches, verify that proofs use only explicit fast-running tactics (no `aesop`/`grind`/`exact?`), build the project, and commit on pass. Any drift back toward high-cost automation gets rewritten by hand.
4. **Iterate.** Rinse and repeat every ~15 minutes. When the Aristotle queue stalls, equivalent helpers are proved locally.

**Design priorities:**
- **Readable proofs.** Each step should say what it's doing: `rcases`, `simp [specific_lemma]`, `rw`, `exact`, `omega`, `induction`, `cases`. Reserve `decide`/`simp +decide`/`omega` for decision procedures. Reject generic search tactics.
- **Definitional fidelity to Rocq.** Where the Rocq proof uses a specific construction (e.g. `mem2`, `Moebius_path`, `valid_contract`), the Lean version mirrors it. Early in the port two definitions (`MoebiusPath` and `ValidContract`/`CReducible`) were trivially true placeholders — both have since been replaced with real content.
- **No hidden sorries.** Every theorem on the main chain traces back to sorries that are explicitly listed in the progress bar; none are buried behind `True` propositions or `axiom`.

### Build

```powershell
elan
lake exe cache get
lake build
```

Math overview: see [`FourColor/README.md`](FourColor/README.md).

### Blueprint

Mathematical blueprint (LaTeX + dependency graph) lives under `blueprint/`. It
maps each definition / theorem to its Lean declaration via `\lean{...}` and
records dependencies via `\uses{...}`. To build locally:

```bash
pip install leanblueprint
lake build                # so checkdecls can resolve declaration names
leanblueprint pdf         # blueprint/print/print.pdf
leanblueprint web         # blueprint/web/
leanblueprint checkdecls  # verify every \lean{...} resolves
leanblueprint serve       # local preview at http://localhost:8000
```

`.github/workflows/blueprint.yml` builds the blueprint on manual dispatch only
(it used to publish to GitHub Pages; Pages now serves the informalization site).

### Comparator

The headline statements (`four_color`, `four_color_finite`,
`four_color_hypermap`) are mirrored in `Challenge.lean` (with `sorry`) and
re-exported from the proven side via `Solution.lean`. The
[`leanprover/comparator`](https://github.com/leanprover/comparator) tool
verifies that a solution proves the same propositions as the challenge using
only the permitted axioms.

Configuration: [`config.json`](config.json). Run with:

```bash
lake build Challenge Solution
comparator config.json
```

Comparator will reject the solution while any of the 12 downstream sorries
remain open; once the proof chain is closed it will accept.

### Credits

Original Rocq formalization by Georges Gonthier et al. (Microsoft Research & INRIA, 2006-2018). Lean 4 port performed with substantial help from [Aristotle](https://aristotle.harmonic.fun), authored as commit co-author throughout the repository.
