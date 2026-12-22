# NOTICE — vendored red-black tree library

The Lean files in this directory (`Basic.lean`, `WF.lean`, `Depth.lean`, `Alter.lean`,
`Lemmas.lean`), the umbrella module `../RBTree.lean`, and `README.md` are copied **verbatim**
from the `RBTree` library of
[leanprover-community/batteries-recycling](https://github.com/leanprover-community/batteries-recycling),
which collects modules retired from [Batteries](https://github.com/leanprover-community/batteries)
(the red-black map left Batteries on 2026-10-05; Lean's own `Std.TreeMap`, its replacement, is a
size-balanced tree, not a red-black one).

## Source

| | |
|---|---|
| Repository | `leanprover-community/batteries-recycling` |
| Commit | `966bfe1e564821a4681a8cdf4573efdd074b8b63` (2026-12-16) |
| Lean toolchain upstream | `leanprover/lean4:v4.37.0` |
| Copied on | 2026-11-14, from `b655c13f6e99c9dd1216ffce7c53afbd520553d7` (2026-11-04, `v4.36.0-rc2`); updated 2026-12-21 |

## Original copyright and licence

Each file keeps its original header verbatim, for example:

```
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
```

`LICENSE` in this directory is upstream's Apache License 2.0, copied verbatim. This directory is
licensed under Apache-2.0 only, not under the MIT option of the rest of Oris (the root `LICENSE`
says so); Apache-2.0 is compatible with Oris's `MIT OR Apache-2.0`. Upstream's `README.md`,
copied verbatim, links `../LICENSE`, which here would be `Lean/LICENSE`: the license it means is
`LICENSE` in this directory.

## Changes from upstream

**None to the Lean sources.** The one deviation is in how the library is built: upstream's
`lakefile.toml` requires Batteries from its `main` branch (its `cell-network` branch when first
copied); `../lakefile.toml` here pins Batteries to the release tag `v4.37.0`, the tag matching the
library's own toolchain. The library builds unchanged against it, and the audit
(`../Tools/Audit.lean`, `lake exe audit`) checks every declaration defined in its modules, private
and auxiliary ones included, whatever their names (standard axioms only, no `sorry`).

**Update of 2026-12-21** (toolchain `v4.36.0-rc2` to `v4.37.0`): the files were taken again from
upstream's commit above, its toolchain bump. Between the two commits upstream changed one line of
the library: `Basic.lean` imports `Batteries.Linter.Misc` instead of `Batteries.Tactic.Lint.Misc`,
which Batteries `v4.37.0` deprecates. Every file here is again byte for byte upstream's.

Any future change to a file here must be recorded in this section, file by file, with its
reason, as `../../docs/errata/README.md` does for the HPHA reference.

## Why vendored

The library is no longer actively maintained upstream, and every package in a Lean build must
share one Lean toolchain: depending on it directly would tie Oris's proofs to whatever toolchain
upstream last used. Vendoring lets Oris move toolchains on its own schedule while keeping the
provenance auditable.
