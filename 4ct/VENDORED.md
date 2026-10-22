# Vendored: corun1024/4ct

This directory is an unmodified copy of **Chris Emery's** complete Lean 4
formalisation of the Four Colour Theorem:

- Upstream: <https://github.com/corun1024/4ct>
- Pinned commit: `3db71e0a786a1f19be04c5266fe3d06fed216885` (2026-09-16, "Add formalization.yaml")
- Licence: MIT, Copyright (c) 2026 Chris Emery — see [`LICENSE`](LICENSE), which also
  carries the CeCILL-B article 5.3.4 credits to Georges Gonthier and Benjamin
  Werner's Coq proof ([rocq-community/fourcolor](https://github.com/rocq-community/fourcolor)).
  Those credits must be kept in any redistribution.

It is a separate Lake project (its own `lakefile.toml`, `lean-toolchain`
`leanprover/lean4:v4.34.0-rc2`, and Mathlib pin). Build it from this directory
with `./build.sh`, exactly as upstream documents. Nothing here is edited; the only
addition is this file. To update, replace the tree with a newer upstream commit
and change the hash above (and regenerate `site/data/decls*.json`).

The informalization site in [`../site/`](../site/) explains this proof; it is
not part of it, and nothing in the site is trusted by the proof.
