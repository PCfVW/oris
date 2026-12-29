# macOS checks, run locally

*Status: in use since 2026-12-29 (pull request #46).*

## How to use it

On the Mac, once: `scripts/macos/install.sh`, then install GitHub's CLI (`brew install gh`) and
run `gh auth login`. Then, whenever the Mac is available (from any checkout of the repository;
the checks run in a clone of their own, `~/oris-mac`, or `$ORIS_MAC_DIR`):

```
scripts/macos/pending.sh          # what still needs a check, with the command for each
scripts/macos/check.sh            # main
scripts/macos/check.sh pr/45      # a pull request's head
scripts/macos/check.sh --no-status <branch or commit>   # check without posting a status
```

A run takes the time of the Rust lanes on two toolchains, the Zig tests in three modes, the
trace corpus and the C smoke test. Its output also goes to `~/oris-mac.log`. It exits 0 when
every check passed. The status it posts, `macOS (local)`, shows on the commit and on any pull
request whose head it is. It is informational: the `main protection` ruleset does not require
it. A commit that has none has not been checked on macOS.

To run the macOS legs on GitHub instead (when runners are available), dispatch the workflows by
hand, e.g. `gh workflow run rust-ci.yml --ref <branch>`, for `rust-ci.yml`, `zig-ci.yml`,
`c-abi-ci.yml` and `trace-ci.yml`.

**A change to a macOS leg's steps in one of those four workflows changes `check.sh` in the same
commit** (the root `CLAUDE.md`).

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
- `check.sh [--no-status] [ref]`: checks out `ref` (default `main`; `pr/<n>` for a pull
  request's head) in a work tree of its own and runs every macOS leg's commands: the Rust lanes
  on both toolchains (`check` in `rust-ci.yml`), `zig fmt` and the Zig tests in the three
  optimize modes (`build-test` in `zig-ci.yml`), `tracegen verify` (`tracegen` in
  `trace-ci.yml`), the trace corpus on both ports, rejected traces included (`parity`), and the
  C smoke test (`smoke-test` in `c-abi-ci.yml`). Logs to `~/oris-mac.log`, then posts the commit
  status (`--no-status` skips it).
- `pending.sh`: lists `main` when its tip has no successful `macOS (local)` status (and how many
  commits back the last success is), and the head of every open pull request without one.

## Commits

1. `docs(ci): plan macOS checks off the PR path` (this file).
2. `ci: macOS legs on manual dispatch only`.
3. `ci(macos): the local check scripts, in the repo`.
4. `ci(macos): record local runs as commit statuses, list what is pending`.
5. `docs: macOS checks run locally`.

## Verification

This pull request's own CI must queue no macOS job and pass every required check without an
override. The scripts pass `bash -n`; `check.sh` and `pending.sh` run on the Mac.

## As built

- **Measured on this pull request's CI** (commit 2): no macOS job was queued, and the `Zig CI`,
  `C-ABI CI`, `Trace CI` and `Lean CI` aggregates passed (`Rust CI` waited on Miri). So the
  matrix expression `fromJSON(github.event_name == 'workflow_dispatch' && '[...]' || '[...]')`
  works, and the aggregate jobs, which read job results, need no change.
- **Two gaps closed** against the former out-of-repo script: it did not run `tracegen verify`,
  and it checked a rejected trace's message only, where `trace-ci.yml` also requires a non-zero
  exit and an empty stdout.
- **Guards the plan did not spell out**: `check.sh` checks the `gh` login before the run (not
  after half an hour of checks), refuses to post when the run changed the work tree, and refuses
  when the checks stopped before the end (the logged block runs in a piped subshell, where an
  `exit` ends only the block, so a completion marker tells an aborted run from a clean one). The
  scripts stay within the bash 3.2 that macOS ships.
- **`pending.sh` lists `main` once**, not commit by commit: checking the tip covers every
  earlier change, and a status is per commit.
- **Not run here**: `install.sh` and `check.sh` need the Mac; `pending.sh` was run read-only from
  Windows (it listed `main` and pull requests #44, #45 and #46, none with a status yet).
  `shellcheck` is clean on all three.

## Not in this change

A self-hosted runner (the repository is public, and the Mac is offline most days, so queued
jobs would expire); making `macOS (local)` a required check.
