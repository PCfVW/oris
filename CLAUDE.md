# Claude Code Instructions — Oris

Oris is a two-port monorepo: `Rust/` (the `orisnik` crate) and `Zig/` (the `orisnitsa`
module), both faithful ports of Dimitar Lazarov's HPHA (2007). See `BRIEF.md` for design
rationale and the Bulgarian naming family, `ROADMAP.md` for milestones and the cross-port
invariant. `Lean/` holds machine-checked Lean 4 proofs about the algorithms `orisnik` runs (see
`Lean/README.md`).

## Coding conventions

- When editing under `Rust/`, apply **`Rust/CONVENTIONS.md`** in full — every annotation,
  doc-comment, and `unsafe`/provenance rule is mandatory.
- When editing under `Zig/`, apply **`Zig/CONVENTIONS.md`** in full.
- When editing under `Lean/`, apply **`Lean/CONVENTIONS.md`** in full — kernel-only proofs, the
  transcription rules and statement honesty are mandatory.
- Each port, and `Lean/`, has its own `CLAUDE.md` (next to its `CONVENTIONS.md`) with
  language-specific build and test gates.

## The cross-port invariant (both ports)

The project's defining property (see `ROADMAP.md`): an identical public alloc/free sequence
must produce **identical internal state transitions** across both ports — same bucket-page
spawns, same tree-rotation count, same coalescing operations, same final RSS.

Any change to size-class math, tree rotation, coalescing order, or on-heap metadata layout in
one port must be mirrored in the other. The trace gate enforces this (`trace-ci.yml`;
`docs/traces.md`): every trace under `examples/traces/` must replay to its committed
`.record` — written by the HPHA oracle — on both ports. Treat such changes as touching that
gate:

- A state transition added, removed or moved emits its `letopis` event at the same point in
  Rust (`chronicle!`), Zig (`if (config.trace) self.tap.emit(...)`) **and**
  `Cpp/oracle/letopis.patch`, and `examples/traces/EVENTS.md` is updated in the same commit.
- Records are regenerated from the oracle (`Cpp/oracle/build_trace_oracle.ps1`, Windows +
  MSVC), never from a port; both ports must then reproduce them byte for byte.
- A deliberate departure from HPHA that changes state transitions (a fix to a defined but wrong
  behaviour, recorded in `docs/errata/README.md`) is applied to the oracle as well, as
  `Cpp/oracle/errata/E<n>.patch`, in the same commit as the ports' fix.
- `benchmarks/scripts/tracegen` changes regenerate the corpus (`tracegen generate`), and
  `tracegen verify` must pass.
- The Lean model must follow: a change to `rbtree.rs`'s tree logic updates
  `Lean/Oris/RB/Fixup.lean`, a change to its pointer code (any `NodeBase` read or write, or
  their order) updates `Lean/Oris/RB/Heap/Model.lean`, a change to the size arithmetic (`tree.rs`, `bucket.rs`,
  `align.rs`) updates `Lean/Oris/Arith.lean`, and a change to `tree.rs`'s, `block.rs`'s or `list.rs`'s
  memory code (any header, list-link or payload read or write, any `chronicle!`, or their order) or a
  tree node's layout (`NodeBase`, `tag.rs`) updates `Lean/Oris/Mem/`, and a change to `orisnik.rs`'s
  routing updates `Lean/Oris/Mem/Route.lean`, in the same commit, so that `lake build` (which checks
  `Lean/Oris/Mem/Smoke.lean`'s runs), the Rust-against-Lean cross-check and the corpus replay through
  the model (`lake exe memreplay`; `lean-ci.yml`; `Lean/CLAUDE.md`) pass. A regenerated record must
  still replay, and one that `Smoke.lean` copies updates it too.

The invariant covers the allocator's own state. Debug-only diagnostic storage (the record-book
pages, callstack contents) is outside it: record size and page capacity differ between the
ports, and a Rust instance used through `GlobalAlloc` records no callstack. The table of bucket pages
(`pages.rs`, `pages.zig`; `docs/errata/README.md` E6) is outside it too: HPHA has none, so it has no
trace event and is not counted in `allocated()`. Both ports keep the same one, so a change to it in one
is mirrored in the other. Rotation counts across
`Drop`/`deinit` are not comparable either (`orisnik` releases memory by read-only walks, `orisnitsa`
calls `purge`): compare state before teardown. See `ROADMAP.md`'s scope note.

## macOS

The workflows run their macOS legs only on a manual dispatch (`workflow_dispatch`), not on pull
requests, pushes or the weekly schedule. macOS is checked instead, about every other week and
before a release, on the maintainer's Mac by `scripts/macos/check.sh`, which posts the commit
status `macOS (local)` (informational, not a required check); `scripts/macos/pending.sh` lists
what has none. A change to a
macOS leg's steps in `rust-ci.yml`, `zig-ci.yml`, `c-abi-ci.yml` or `trace-ci.yml` changes
`check.sh` in the same commit. See `scripts/macos/README.md`.

## License header

Every source file begins with `// SPDX-License-Identifier: MIT OR Apache-2.0` (both `.rs` and
`.zig`; `.lean` files use `-- SPDX-License-Identifier: MIT OR Apache-2.0`, and the vendored
`Lean/RBTree/` keeps its upstream headers). The reference C++ under `Cpp/` keeps its original 2007 copyright header verbatim — do
not modify it.

## Shell environment

The user runs PowerShell on Windows. Use `$env:VAR="value";` for environment variables and
semicolons to chain commands (not `&&`); use forward slashes in paths passed to cargo/zig.
