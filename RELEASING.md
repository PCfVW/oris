# Releasing Oris

Both ports ship in lockstep (see [`ROADMAP.md`](ROADMAP.md#versioning-policy)): one
`vX.Y.Z` git tag drives both [`rust-publish.yml`](.github/workflows/rust-publish.yml)
(crates.io) and [`zig-release.yml`](.github/workflows/zig-release.yml) (a GitHub
Release asset). This is the checklist for cutting one.

Both publish workflows now verify, on the tagged commit itself, that their manifest's
version matches the tag — a mismatch fails the job immediately rather than publishing
a silently-inconsistent release. That check is a safety net, not a substitute for
doing step 1 correctly.

The release work goes through a pull request (the `main protection` ruleset requires one), on a
branch **not named like the tag**: `release/vX.Y.Z` (as v0.1.1's was) or a descriptive name
(`v0.3.0-invariant-verification`), never plain `vX.Y.Z`. A branch and a tag sharing a name make
`git push origin vX.Y.Z` fail with "src refspec vX.Y.Z matches more than one", and
`git checkout vX.Y.Z` ambiguous — v0.3.1's branch was `v0.3.1`, and its tag push hit exactly that.

## 0. Verification status — read before trusting a green tick

What each platform has actually been shown to do. Update this section when something changes.

State as of PR #4 (the v0.2.0 branch), CI run on the hosted runners — all 25 checks green:

| Surface | Windows | Linux | macOS (Apple silicon runner) |
|---|---|---|---|
| Rust, default + `debug-allocator`: clippy, tests, MSRV 1.85 and stable | CI | CI | CI |
| `tests/debug_global_allocator.rs` (`harness = false`, real `#[global_allocator]`) | CI | CI | CI — after a fix, see below |
| Miri, default + `nightly` and `debug-allocator` (separate job, ~20 min) | — | CI | — (host-agnostic) |
| Zig `zig build test` (Debug / ReleaseSafe / ReleaseFast), incl. the leak probe and the example | CI | CI | CI |
| Leak probe's termination check (`build.zig`) | exit code 3 | SIGABRT | SIGABRT — the assumption held |
| C smoke test, both ports | CI | CI | CI |
| `zig build docs` (one cell) | — | CI | — |
| Rust example (`catch_an_overrun`) | CI | CI | CI |
| ReleaseSmall (Zig), local WSL/Windows only — not in the CI matrix | local | local | never run |
| `zig-release.yml` / `rust-publish.yml` themselves | never run: a `workflow_dispatch` of `zig-release.yml` would *create a real GitHub Release* for the tag typed, and `rust-publish.yml` publishes — so their steps are reproduced by hand (below) instead |

v0.3.0 additions, as of PR #8 (the v0.3.0 branch), CI run on the hosted runners:

| Surface | Windows | Linux | macOS (Apple silicon runner) |
|---|---|---|---|
| Rust `--features trace`: clippy, tests (MSRV 1.85 and stable) | CI | CI | CI |
| Miri, `nightly` + `trace` features, doc tests included | — | CI — after a fix, see below | — (host-agnostic) |
| Zig `zig build test` incl. the `.trace = true` instantiation (Debug / ReleaseSafe / ReleaseFast) | CI | CI | CI |
| Trace corpus (20 traces): `orisnik` and `orisnitsa` reproduce every record; the 12 rejected traces are refused with their message | CI | CI | CI |
| Trace corpus: HPHA oracle (patched scratch copy, MSVC) writes every record and refuses every rejected trace | CI | n/a (Win32-only) | n/a |
| `tracegen verify` (corpus + bench checksums) | CI | CI | CI |
| Benchmark tools build (`bench-rust`, `aggregate`, the two shims, `bench-zig`) | — | CI | — |
| The benchmarks themselves | local | local (WSL2) | never run |

Additions since v0.3.2 (the Lean proofs, `Lean/`; the audit of 2026-11-15), CI run on the hosted
runners:

| Surface | Windows | Linux | macOS (Apple silicon runner) |
|---|---|---|---|
| Lean: `lake build --wfail`, the axiom audit `lake exe audit`, the kernel replay `leanchecker --fresh Oris` | local | CI | — (host-agnostic) |
| Lean cross-check: `rbtree.rs`'s trace through both Lean models (`lake exe xcheck`) | local | CI | — (host-agnostic) |
| Miri on the cross-check's producer (1,000 steps, chains and root-level fix-ups included) | — | CI | — (host-agnostic) |

Since 2026-12-29 (pull request #46), the macOS column above is no longer checked on pull
requests, pushes or the weekly schedule: GitHub's macOS runners were too scarce (most jobs were cancelled before running a
step), so the four workflows run their macOS legs only on a manual dispatch, and the same checks
run on the maintainer's Mac through `scripts/macos/check.sh`, which records its result as the
commit status `macOS (local)` ([`scripts/macos/README.md`](scripts/macos/README.md)).

The publish workflows do not run Lean: `Lean/` ships in neither the crate nor the Zig tarball, so
its gates are checked through `lean-ci.yml` and step 5 below.

What the first CI runs found, so it is not forgotten:

- **v0.3.0 — every replay step of `trace-ci.yml` failed silently**: GitHub runs `shell: bash`
  as `bash -e -o pipefail`, so the first rejected trace's *expected* non-zero exit ended the step
  at `cmd; code=$?`, before any check ran or any message was printed. Fixed with `set +e` in
  those steps; the local reproduction had run the loops without `-e`. Lesson: reproduce a
  workflow step under the shell GitHub actually uses, `bash --noprofile --norc -e -o pipefail`.
- **v0.3.0 — Miri failed on `Recorder`'s doc example**, the first doc test to allocate: a doc
  test is built without `cfg(test)`, so it reached the real `mmap`, whose trimming Miri cannot
  model. The local Miri runs had been filtered to the unit tests. Fixed by compiling the example
  out under Miri (its calls stay Miri-covered by a unit test); the rule is now in
  `Rust/CONVENTIONS.md`. Lesson: run the Miri gate unfiltered before a tag.

- **`debug_global_allocator` failed on macOS only**: the first measured pass left 160 bytes
  behind — lazily-initialized platform state (backtrace / hashing), not a leak. Fixed by a whole
  unmeasured warm-up pass. Lesson: a `requested()` balance test must warm up *everything* first.
- **`zig-release.yml` would have failed at its own tarball build-test**: its hard-coded package
  list omitted `examples/`, which `build.zig`'s `test` step runs. Found by reading the workflow
  while planning a dry run; fixed. **The tarball file list in `zig-release.yml`, `build.zig.zon`'s
  `.paths` and the `tar` line must be kept in sync by hand** — when `build.zig` starts referencing
  a new path, check all three.

Reproducing the release workflows without publishing: run their steps in a scratch directory —
for Zig, copy the files the workflow copies, `tar` them, extract, and `zig build test` /
`-Doptimize=ReleaseSafe` there; for Rust, `cargo publish --dry-run --allow-dirty` plus the
gauntlet in step 5 below.

## 1. Bump versions

Three places, kept in sync by hand:

- `Rust/Cargo.toml` — `version = "X.Y.Z"`
- `Zig/build.zig.zon` — `.version = "X.Y.Z"`
- `Rust/src/lib.rs` — `#![doc(html_root_url = "https://docs.rs/orisnik/X.Y.Z")]`

## 2. Update `CHANGELOG.md`

Move every bullet under `## [Unreleased]` into a new, dated `## [X.Y.Z] - YYYY-MM-DD`
section (the file has an HTML comment marking where). Leave `## [Unreleased]` in
place, empty, for the next cycle.

## 3. Update `SECURITY.md`

- The "Supported versions" table: move `main (pre-release)` → the new `X.Y.x` line as
  supported; the `< 0.1.0` row becomes historical.
- The blockquote note ("as of this writing... only the published package registries
  still hold name-reservation stubs") no longer applies once this release lands —
  reword or remove it.

## 4. Update the README status paragraphs and the roadmap

- `ROADMAP.md`: flip the milestone's header to `✅ *Released <date>*` (as v0.1.0's is) and
  drop its "Progress (unreleased)" line.
- Refresh the test counts quoted in the root `README.md`, `Rust/README.md` and `Zig/README.md`
  (they describe the released version), and turn any "unreleased, on `main`" wording into
  plain present tense.

- Root `README.md`'s Status section ("Not yet released...").
- `Rust/README.md` ("not yet published to crates.io... the 0.0.0 release currently
  live on crates.io only reserves the name").
- `Zig/README.md` ("not yet tagged as a release").

## 5. Run the full local gauntlet on the exact commit being tagged

- `cargo fmt --check && cargo clippy --all-targets -- -D warnings && cargo test`
- `cargo +nightly test --features nightly`
- `cargo +nightly miri test --features nightly` with
  `MIRIFLAGS="-Zmiri-strict-provenance -Zmiri-tree-borrows"` — every Miri run here
  **unfiltered**, doc tests included (v0.3.0's first hosted run caught a doc example the
  filtered local runs had skipped); on a Windows host, also with
  `--target x86_64-unknown-linux-gnu`, the target CI's Miri jobs run on
- `cargo clippy --all-targets --features debug-allocator -- -D warnings`,
  `cargo test --features debug-allocator` and
  `cargo +nightly miri test --features debug-allocator` (same `MIRIFLAGS`) — the opt-in debug
  subsystem, including the global-allocator integration test
  (the Miri debug-allocator run takes about twenty minutes — start it early), plus
  `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps` both with and without
  `--features debug-allocator --document-private-items`, and `cargo clippy --release
  --all-targets` / `cargo test --release` in both feature configurations (the release profile
  compiles out the address-stability tripwire, so it exercises different code)
- `cargo +1.85 clippy --all-targets -- -D warnings` (and with `--features debug-allocator`)
  and `cargo +1.85 test` — the MSRV
- The trace subsystem: `cargo clippy --all-targets --features trace -- -D warnings`,
  `cargo test --features trace` (also `--release`, and on 1.85), and
  `cargo +nightly miri test --features nightly,trace` (same `MIRIFLAGS`)
- The docs as docs.rs builds them: `RUSTDOCFLAGS="--cfg docsrs -D warnings" cargo +nightly doc
  --no-deps --features <the list in Cargo.toml's [package.metadata.docs.rs]>` (rust-ci.yml's
  nightly-feature job does the same)
- The trace gate by hand: every trace under `examples/traces/handwritten/` and `generated/`
  through `cargo run --example replay --features trace`, `zig build replay` and, on Windows, the
  HPHA oracle (`Cpp/oracle/build_trace_oracle.ps1`) must equal its `.record`, and every trace
  under `rejected/` must be refused with its `.expected` message; and
  `cargo run --release -- verify` in `benchmarks/scripts/tracegen`
- The C smoke test, `tests/c-abi/smoke.c`, against **both** ports' built libraries (see
  `.github/workflows/c-abi-ci.yml` for the exact commands)
- `zig fmt --check build.zig build.zig.zon src examples`
- `zig build test` and `zig build test -Doptimize=ReleaseSafe`, then
  `zig build -Doptimize=ReleaseFast`
- The Lean proofs, from `Lean/` (`Lean/CLAUDE.md` gives the exact commands and expected output):
  `lake build --wfail`, `lake exe audit` (it must print `standard axioms only` and `clean`),
  `lake env leanchecker --fresh Oris`, and the cross-check
  (`cargo test ... print_lean_model_cross_check_trace -- --ignored --nocapture | grep '^XC' |
  lake exe xcheck`, with `pipefail` on): 20,000 operations, 0 mismatches, every coverage item
  non-zero
- macOS: the commit being tagged has a `macOS (local)` status of `success`
  (`scripts/macos/check.sh main` on the Mac; `scripts/macos/pending.sh` lists what lacks one), or
  a manual run (`gh workflow run`) of `rust-ci.yml`, `zig-ci.yml`, `c-abi-ci.yml` and
  `trace-ci.yml` on it is green with its macOS legs
- Confirm the last push of this commit to `main` shows green on **Rust CI**, **Zig CI**,
  **C-ABI CI**, **Trace CI** and **Lean CI** (their five aggregators are the required checks of
  the `main protection` ruleset: the first four since v0.3.0, **Lean CI success** since
  2026-11-15). The publish/release workflows themselves independently re-run the Rust gauntlet
  and the Zig Debug/ReleaseSafe/ReleaseFast + packaged-tarball build-test, but neither the C-ABI
  smoke test, the trace gate nor the Lean gates, so check those here).

## 6. Tag and push

```sh
git tag -a vX.Y.Z -F <message-file>   # annotated, as every Oris tag is: title line + summary
git push origin refs/tags/vX.Y.Z      # the full ref: unambiguous even if a branch shares the name
```

This fires both `rust-publish.yml` and `zig-release.yml`. Watch both runs; either
one's version-consistency check failing means step 1 was missed or is out of sync —
fix and re-tag rather than trying to patch a partially-published state.

## 7. Post-release verification

- `https://crates.io/crates/orisnik` shows the new version.
- `https://docs.rs/orisnik/X.Y.Z` built successfully, **with the feature-gated API**: a page
  such as `https://docs.rs/orisnik/X.Y.Z/orisnik/letopis/` exists and is labelled "Available on
  crate feature `trace` only" (v0.3.0's pages lacked every feature-gated item).
- `https://github.com/PCfVW/oris/releases` has the new `orisnitsa-vX.Y.Z.tar.gz`
  asset, with the release notes' `zig fetch` hash matching what `zig-release.yml`
  computed.
- The root `README.md` badges (crates.io version, Zig release version) resolve to the
  new version.
- `zig fetch --save=orisnitsa <the release asset URL>` succeeds from a scratch
  project, matching the release notes' own instructions.
