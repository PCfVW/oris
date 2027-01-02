# Oris

*A high-performance heap allocator, after the folk-allotters of fate.*

A Rust and Zig port of Dimitar Lazarov's **HPHA** (2007).

[![Rust CI](https://github.com/PCfVW/oris/actions/workflows/rust-ci.yml/badge.svg)](https://github.com/PCfVW/oris/actions/workflows/rust-ci.yml)
[![Zig CI](https://github.com/PCfVW/oris/actions/workflows/zig-ci.yml/badge.svg)](https://github.com/PCfVW/oris/actions/workflows/zig-ci.yml)
[![Trace CI](https://github.com/PCfVW/oris/actions/workflows/trace-ci.yml/badge.svg)](https://github.com/PCfVW/oris/actions/workflows/trace-ci.yml)
[![Lean CI](https://github.com/PCfVW/oris/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/PCfVW/oris/actions/workflows/lean-ci.yml)
[![crates.io](https://img.shields.io/crates/v/orisnik?logo=rust&label=orisnik)](https://crates.io/crates/orisnik)
[![Zig release](https://img.shields.io/github/v/release/PCfVW/oris?logo=zig&label=orisnitsa&color=f7a41d)](https://github.com/PCfVW/oris/releases)
[![docs.rs](https://img.shields.io/docsrs/orisnik?logo=docsdotrs)](https://docs.rs/orisnik)
[![MSRV](https://img.shields.io/badge/MSRV-1.85-blue?logo=rust)](Rust/Cargo.toml)
[![Zig](https://img.shields.io/badge/Zig-0.16.0-f7a41d?logo=zig)](https://ziglang.org/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](#license)

**Document revision 0.8. v0.3.2 has shipped: both the `orisnik` (Rust) and `orisnitsa` (Zig) allocator cores are released, in lockstep.**

## Status

- **`orisnik` (Rust)** — v0.3.2 is released: the bucket (small-allocation) and red-black-tree best-fit (large-allocation) sub-allocators, plus the three public surfaces (`oris_*` C-ABI, `GlobalAlloc`, an optional `Allocator` trait), and — new in v0.2.0 — an opt-in debug allocator (guard bytes, allocation records, leak detection, `check()`/`report()`; see the [user guide](docs/debug-allocator.md)). 118 tests (216 with the debug allocator, 130 with traces), the entire public surface Miri-covered. See [Rust/README.md](Rust/README.md) for details and [CHANGELOG.md](CHANGELOG.md) for what shipped.
- **`orisnitsa` (Zig)** — v0.3.2 is released: the same bucket and red-black-tree best-fit sub-allocators, plus the three public surfaces (`Orisnitsa`'s own methods, a `std.mem.Allocator` vtable, the `oris_*` C-ABI), and the same opt-in debug allocator (`OrisnitsaWith(.{ .debug = true })`). 210+ tests, verified in Debug/ReleaseSafe/ReleaseFast on Windows and Linux in CI and on macOS locally — Zig's analog of the Rust port's Miri gate. See [Zig/README.md](Zig/README.md) for details and [CHANGELOG.md](CHANGELOG.md) for what shipped.
- Both ports **ship in lockstep** (see [Versioning policy](ROADMAP.md#versioning-policy)): one version number means the same feature set and the same internal state transitions on both sides. See [RELEASING.md](RELEASING.md) for the checklist that cuts each release.
- **Machine-checked proofs (new, unreleased).** [Lean/](Lean/README.md) proves, in Lean 4 and on the kernel alone, that the large-allocation path of `orisnik` is correct over every sequence of calls that respects their contracts: live allocations never overlap, the program's data survives every reallocation, up to the smaller of the two sizes, and nothing leaks. The proofs are about a model of the Rust code written by hand, single-threaded; CI compares the model with the running Rust on 20,000 red-black tree operations, and replays the trace corpus through it (22,110 operations, 7,489 of them with steps on the large-allocation path). The small-allocation path is not proven yet ([what is assumed and not covered](Lean/README.md#what-is-proven-assumed-and-not-covered)).
- **v0.3.0 checks that promise instead of arguing it.** An allocation *trace* replayed by `orisnik`, by `orisnitsa` and by the 2007 HPHA reference itself must produce a byte-identical *transition record* — every page spawn, split, merge, tree insertion and rotation. The corpus (19 traces at v0.3.0, 20 today) does, checked on every pull request and push to `main` (`trace-ci.yml`). The same milestone brings the first benchmarks: trace replay against the system allocator, mimalloc, jemalloc, snmalloc and Zig's allocators, and mimalloc-bench. See [docs/traces.md](docs/traces.md) and [benchmarks/](benchmarks/README.md).

The two foundational documents:

- **[BRIEF.md](BRIEF.md)** — design rationale, etymological grounding, target workloads, prior-art positioning
- **[ROADMAP.md](ROADMAP.md)** — milestones, versioning policy, the cross-language invariant

And, for using the allocator rather than understanding it:

- **[docs/debug-allocator.md](docs/debug-allocator.md)** — the debug allocator's user guide: what it catches, how to read its messages, the `#[global_allocator]` recipe. Runnable examples: `cargo run --example catch_an_overrun --features debug-allocator` (from `Rust/`), `zig build example` (from `Zig/`).
- **[docs/traces.md](docs/traces.md)** — traces and transition records: replaying a trace, recording your own program, the corpus and the CI gate that holds both ports to HPHA (new in v0.3.0).
- **[benchmarks/](benchmarks/README.md)** — how Oris compares with the allocators in use today, and the protocol behind every number ([methodology](benchmarks/methodology.md)) (new in v0.3.0).

## Structure

- **[Cpp/](Cpp/)** — the canonical HPHA reference source from 2007, included for diff and reference purposes. See [Cpp/NOTICE.md](Cpp/NOTICE.md) for the license trail.
- **[Rust/](Rust/)** — the `orisnik` crate (targets Rust 1.85 / edition 2024), released at v0.3.2 on crates.io.
- **[Zig/](Zig/)** — the `orisnitsa` module (targets Zig 0.16.0), released at v0.3.2 as a GitHub Release asset.
- **[examples/traces/](examples/traces/GRAMMAR.md)** — the trace corpus: the trace and transition-record grammars, the event table, and 20 traces with the records HPHA writes for them.
- **[benchmarks/](benchmarks/README.md)** — the trace generator, the benchmark harnesses, the mimalloc-bench integration, and the results.
- **[Lean/](Lean/README.md)** — Lean 4 proofs about the algorithms `orisnik` runs (size arithmetic, the red-black tree, the large-allocation path), with a vendored verified red-black tree library ([NOTICE](Lean/RBTree/NOTICE.md)).
- **[.github/workflows/](.github/workflows/)** — CI for both ports (Windows and Linux; macOS on a manual run and locally, [`scripts/macos/`](scripts/macos/README.md); Rust adds a Miri soundness lane), the cross-port trace gate (both ports on the same OSes, HPHA on Windows), plus tag-driven publishing: crates.io via Trusted Publishing, and a re-rooted Zig release asset — both fire off the same `vX.Y.Z` tag.

## Coding conventions

Both ports follow the [Amphigraphic](https://github.com/PCfVW/Amphigraphic-Strict) `Grit`
discipline, extended for a high-performance heap allocator (`Grit-ORIS`):

- **[Rust/CONVENTIONS.md](Rust/CONVENTIONS.md)** — `orisnik`
- **[Zig/CONVENTIONS.md](Zig/CONVENTIONS.md)** — `orisnitsa`
- **[Lean/CONVENTIONS.md](Lean/CONVENTIONS.md)** — the Lean proofs (kernel-only proofs, transcription discipline)

The two ports share the cross-port-invariant discipline (see [ROADMAP.md](ROADMAP.md)): an
identical public alloc/free sequence must produce identical internal state transitions across both
ports, checked by replaying the trace corpus in CI ([docs/traces.md](docs/traces.md)). A change to
the tree logic or the size arithmetic must also be mirrored in the Lean model.
The `CLAUDE.md` files (repo root, one per port, and one for `Lean/`) wire these conventions into AI-assisted edits.

## License

Dual-licensed under [MIT](LICENSE-MIT) OR [Apache-2.0](LICENSE-APACHE), at your option — see [LICENSE](LICENSE).

The HPHA reference source under `Cpp/` retains its original 2007 copyright header verbatim and is included under the same dual license, consistent with the public license trail established by the [Open 3D Engine](https://github.com/o3de/o3de) project. See [Cpp/NOTICE.md](Cpp/NOTICE.md) for full provenance.

The red-black tree library vendored under `Lean/RBTree/` is licensed under Apache-2.0 only, not under the MIT option. See [Lean/RBTree/NOTICE.md](Lean/RBTree/NOTICE.md).
