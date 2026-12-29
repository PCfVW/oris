# macOS checks, run locally

*Status: planned, 2026-12-29.*

## Problem

Four workflows (`rust-ci.yml`, `zig-ci.yml`, `c-abi-ci.yml`, `trace-ci.yml`) run a `macos-latest`
leg in their matrix, so every pull-request push queues 8 macOS jobs. GitHub's macOS arm64
runners are capacity-constrained: on pull requests #40 to #45, most of those jobs were cancelled
before running a step ("The job was not acquired by Runner of type hosted even after multiple
attempts"). Each workflow's required check (`Rust CI success`, `Zig CI success`, `Trace CI
success`, `C-ABI CI success`) then failed, and every merge needed an administrator's override.

## Decisions (2026-12-29)

- **GitHub runs the macOS legs on manual dispatch only** (`workflow_dispatch`). Pull requests,
  pushes to `main` and the weekly schedule run Ubuntu and Windows.
- **The macOS checks run on the maintainer's Mac** (Apple Silicon), about every other week,
  through the scripts in this directory, which run what the macOS legs run.
- **Each local run is recorded as a GitHub commit status** on the commit it checked (context
  `macOS (local)`), informational, never required; a script lists the commits that still need
  one.
- **The scripts live in the repository**, next to the workflows they mirror.

## Design

- `install.sh`: installs what the macOS legs need (Xcode Command Line Tools, Rust stable and
  1.85 with clippy and rustfmt, Zig 0.16.0). Idempotent.
- `check.sh [ref]`: checks out `ref` (default `main`) in a work tree of its own and runs every
  macOS leg's commands: the Rust lanes on both toolchains, `zig fmt` and the Zig tests in the
  three optimize modes, the trace corpus on both ports (the rejected traces too), the C-ABI
  smoke test. Logs to `macos-check.log`, then posts the commit status (`--no-status` skips it).
- `pending.sh`: lists the commits of `main` since the last one with a successful `macOS (local)`
  status, and the head of every open pull request without one.

## Commits

1. `docs(ci): plan macOS checks off the PR path` (this file).
2. `ci: macOS legs on manual dispatch only`.
3. `ci(macos): the local check scripts, in the repo`.
4. `ci(macos): record local runs as commit statuses, list what is pending`.
5. `docs: macOS checks run locally`.

## Verification

This pull request's own CI must queue no macOS job and pass every required check without an
override. The scripts pass `bash -n`; `check.sh` and `pending.sh` run on the Mac.

## Not in this change

A self-hosted runner (the repository is public, and the Mac is offline most days, so queued
jobs would expire); making `macOS (local)` a required check.
