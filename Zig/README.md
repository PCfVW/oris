# orisnitsa

The Zig port of [Oris](https://github.com/PCfVW/oris) — a Rust and Zig port of Dimitar Lazarov's **HPHA** (2007): a single-threaded heap allocator combining a size-class bucket allocator for small allocations with a red-black-tree best-fit allocator for large ones.

[![Zig CI](https://github.com/PCfVW/oris/actions/workflows/zig-ci.yml/badge.svg)](https://github.com/PCfVW/oris/actions/workflows/zig-ci.yml)
[![Zig release](https://img.shields.io/github/v/release/PCfVW/oris?logo=zig&color=f7a41d)](https://github.com/PCfVW/oris/releases)
[![Zig](https://img.shields.io/badge/Zig-0.16.0-f7a41d?logo=zig)](https://ziglang.org/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](https://github.com/PCfVW/oris/blob/main/LICENSE-MIT)
[![Rust sibling: orisnik](https://img.shields.io/crates/v/orisnik?logo=rust&label=rust%20sibling)](https://crates.io/crates/orisnik)

**v0.3.2 is released** as a [GitHub Release](https://github.com/PCfVW/oris/releases) asset. See the [project repo](https://github.com/PCfVW/oris) for the Rust sibling and full history.

## What's here

- A size-class **bucket allocator** for small allocations (up to 256 bytes), backed by fixed-size 64&nbsp;KiB OS pages.
- A red-black-tree **best-fit allocator** for everything larger, with physical-neighbour coalescing.
- Three public surfaces over one shared core:
  - **`Orisnitsa`**'s own methods (`alloc`, `free`, `realloc`, `resize`, `purge`, ...) — the idiomatic Zig entry point.
  - **`allocator()`** — hands out a `std.mem.Allocator` backed by an instance, for `std.ArrayList`/`std.HashMap`/etc.
  - **`oris_*`** — a C-shaped API (`oris_new`, `oris_alloc`, `oris_free`, `oris_realloc`, ...), instance-scoped via an explicit handle — never a hidden global. `zig build` also emits real linkable `liborisnitsa.so`/`.dylib`/`.a` (or `orisnitsa.dll`/`.lib` on Windows) artifacts; pair with [`include/oris.h`](include/oris.h) (vendored here — byte-identical to [the canonical copy](https://github.com/PCfVW/oris/blob/main/include/oris.h), so this package is self-contained) to link from C/C++.
- 210+ tests, verified in Debug and ReleaseSafe (runtime safety checks on) and ReleaseFast (hot path with checks off), on Windows and Linux in CI, and on macOS (Apple Silicon) by a local run of the same checks.
- **64-bit platforms only** — enforced at compile time (see `src/block.zig`'s module doc).
- **Debug allocator (v0.2.0):** instantiate `OrisnitsaWith(.{ .debug = true })` for HPHA's `DEBUG_ALLOCATOR` — trailing guard bytes, payload poisoning, an allocation-record book with callstack capture, `check()` / `report()`, and leak detection in `deinit()`. Detected corruption and leaks panic. The default `Orisnitsa` is unchanged and pays nothing. **[User guide](https://github.com/PCfVW/oris/blob/main/docs/debug-allocator.md)** — what it catches, how to read its messages — and a runnable example: `zig build example`; `zig build docs` generates the API reference into `zig-out/docs/`. Build details in [`INSTALL.md`](https://github.com/PCfVW/oris/blob/main/INSTALL.md).
- **Traces and transition records (v0.3.0):** `orisnitsa.letopis` — `replay`, which runs a language-agnostic allocation trace on `OrisnitsaWith(.{ .trace = true })` and writes the allocator's *transition record* (every page spawn, split, merge, tree insertion and rotation, addresses normalized), and `Recorder`, which captures a program's calls as a trace (also as a `std.mem.Allocator`). The Rust sibling and the 2007 HPHA reference write byte-identical records for the same trace; CI checks it. The hooks exist only in a `.trace = true` instantiation. **[Guide](https://github.com/PCfVW/oris/blob/main/docs/traces.md)**; replay a file with `zig build replay -- <trace>`.

## Quick start

```zig
const std = @import("std");
const orisnitsa = @import("orisnitsa");

var backing: orisnitsa.Orisnitsa = .init();
defer backing.deinit(); // must be called: returns the idle OS pages/arenas (every build)
const gpa = orisnitsa.allocator(&backing);

var list: std.ArrayList(u8) = .empty;
defer list.deinit(gpa);
```

`Orisnitsa.init()` is a pure, `comptime`-constructible value, so a
`var ALLOCATOR: orisnitsa.Orisnitsa = .init();`-style global needs no
`OnceLock`/`LazyLock`-equivalent indirection. See [INSTALL.md](https://github.com/PCfVW/oris/blob/main/INSTALL.md) for build instructions and toolchain requirements — the **Zig 0.16.0** pin in [`build.zig.zon`](build.zig.zon) is load-bearing while Zig is pre-1.0: the `std.mem.Allocator` vtable shape is version-sensitive across releases.

> **Single-threaded only.** The `std.mem.Allocator` `allocator()` hands out has no
> internal locking; calling into the same `Orisnitsa` instance from more than one
> thread concurrently is undefined behaviour. The explicit-instance model (no hidden
> global) makes this easy to scope correctly — one instance per thread — but nothing
> checks it for you.

The Rust sibling is `orisnik`. See the [project brief](https://github.com/PCfVW/oris/blob/main/BRIEF.md) for design rationale and the [roadmap](https://github.com/PCfVW/oris/blob/main/ROADMAP.md) for what ships in each version.

## License

Dual-licensed under [MIT](https://github.com/PCfVW/oris/blob/main/LICENSE-MIT) OR [Apache-2.0](https://github.com/PCfVW/oris/blob/main/LICENSE-APACHE), at your option.

## Development

- Exclusively developed with [Claude Code](https://claude.com/product/claude-code)
- Verified in Debug and ReleaseSafe (`std.testing.allocator` leak detection, runtime safety checks on) as a required CI lane on Windows and Linux (and on macOS by a local run of the same checks), not just a local dev-time check — Zig's analog of the Rust port's Miri gate
- Coding discipline: [Grit-ORIS](CONVENTIONS.md), the Zig dialect of the [Amphigraphic](https://github.com/PCfVW/Amphigraphic-Strict) `Grit` conventions (initially named Gizmo), sharing the [cross-port-invariant](https://github.com/PCfVW/oris/blob/main/ROADMAP.md) rules with the Rust port
