#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# Runs, on an Apple Silicon Mac, what the macOS legs of the CI workflows run (they run on GitHub
# only on a manual dispatch; see README.md): rust-ci.yml's `check` (both toolchains), zig-ci.yml's
# `build-test` (the three optimize modes), trace-ci.yml's `tracegen` and `parity`, and
# c-abi-ci.yml's `smoke-test`. A change to one of those legs changes this script in the same
# commit.
#
# Usage: scripts/macos/check.sh [--no-status] [ref]
#   ref: a branch (default: main), a commit, or pr/<number> for a pull request's head.
#   --no-status: do not post the result to GitHub. Otherwise it is posted, with gh, as the commit
#   status "macOS (local)" of the commit checked (success or failure), unless the run left the
#   work tree with changes, which would make the result not that commit's.
# The checks run in a work tree of their own, $ORIS_MAC_DIR (default: ~/oris-mac), a clone of the
# public repository, so this checkout is never touched; the checks are those of the check.sh in
# the commit checked (this script hands over to it), so a pull request that changes a macOS leg
# and check.sh together is checked by its own steps. Run install.sh first. Output goes to the
# terminal and to $ORIS_MAC_DIR.log.
set -uo pipefail

REF="main"
POST=1
for arg in "$@"; do
  case "$arg" in
    --no-status) POST=0 ;;
    -h|--help) sed -n '3,18p' "$0"; exit 0 ;;
    -*) echo "unknown option: $arg"; exit 2 ;;
    *) REF="$arg" ;;
  esac
done

[ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] || { echo "This script is for Apple Silicon macOS."; exit 2; }
export PATH="$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
if [ $POST = 1 ] && ! gh auth status >/dev/null 2>&1; then
  echo "gh is missing or not logged in: run 'gh auth login', or pass --no-status."; exit 2
fi

DIR="${ORIS_MAC_DIR:-$HOME/oris-mac}"
LOG="$DIR.log"
# Started from inside the work tree, the checkout below would rewrite this file while bash reads it.
if [ -z "${ORIS_CHECK_HANDED_OVER:-}" ] && [ -d "$DIR" ] \
  && [ "$(cd "$(dirname "$0")/../.." && pwd -P)" = "$(cd "$DIR" && pwd -P)" ]; then
  echo "Run check.sh from another checkout of the repository, not from $DIR itself."; exit 2
fi
[ -d "$DIR/.git" ] || git clone -q https://github.com/PCfVW/oris.git "$DIR" || exit 2
cd "$DIR" || exit 2
git fetch -q --prune origin '+refs/heads/*:refs/remotes/origin/*' \
  '+refs/pull/*/head:refs/remotes/origin/pr/*' || exit 2
if git rev-parse -q --verify "origin/$REF^{commit}" >/dev/null; then
  SHA="$(git rev-parse "origin/$REF^{commit}")"
elif git rev-parse -q --verify "$REF^{commit}" >/dev/null; then
  SHA="$(git rev-parse "$REF^{commit}")"
else
  echo "no branch, pull request or commit named $REF"; exit 2
fi
# Forced, and reset: a run that changed a tracked file must not stop every later run.
git checkout -qf --detach "$SHA" && git reset -q --hard "$SHA" \
  && git clean -qfdx -e Rust/target -e Zig/.zig-cache -e Zig/zig-out \
    -e benchmarks/scripts/tracegen/target || exit 2

# Hand over to the check.sh of the commit checked, once (ORIS_CHECK_HANDED_OVER stops a loop).
if [ -z "${ORIS_CHECK_HANDED_OVER:-}" ]; then
  if [ -f scripts/macos/check.sh ]; then
    ORIS_CHECK_HANDED_OVER=1 exec bash scripts/macos/check.sh "$@"
  fi
  echo "warning: $REF has no scripts/macos/check.sh (it predates it): running this script's checks."
fi

# The toolchains CI uses: the current stable (CI installs it on every run, so a new clippy lint
# fails there first), 1.85 (the MSRV), and the Zig version zig-ci.yml pins.
rustup toolchain install stable 1.85 --profile minimal -c clippy -c rustfmt >/dev/null || exit 2
ZIG_PIN="$(sed -n 's/^ *version: "\(.*\)"$/\1/p' .github/workflows/zig-ci.yml | head -1)"
if [ "$(zig version)" != "$ZIG_PIN" ]; then
  echo "zig is $(zig version), zig-ci.yml pins $ZIG_PIN: run install.sh (or update its pin)."; exit 2
fi

# Scratch outputs live outside the work tree, so the tree stays exactly the commit checked.
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

FAILED=()
step() { echo "=== $*"; "$@" || { echo "FAILED: $*"; FAILED+=("$*"); }; }
fail() { echo "FAILED: $1"; FAILED+=("$1"); }
MACHINE="$(sysctl -n machdep.cpu.brand_string), macOS $(sw_vers -productVersion)"

{
echo "Checking $(git rev-parse --short HEAD) ($REF) on $MACHINE"

# rust-ci.yml, job `check`, on both toolchains.
for tc in 1.85 stable; do
  pushd Rust >/dev/null || exit 2
  step cargo +$tc fmt --check
  step cargo +$tc clippy --all-targets -- -D warnings
  step cargo +$tc test
  step cargo +$tc clippy --all-targets --features debug-allocator -- -D warnings
  step cargo +$tc test --features debug-allocator
  step cargo +$tc run --example catch_an_overrun --features debug-allocator
  step cargo +$tc clippy --all-targets --features trace -- -D warnings
  step cargo +$tc test --features trace
  popd >/dev/null || exit 2
done

# zig-ci.yml, job `build-test`, in the three optimize modes.
pushd Zig >/dev/null || exit 2
step zig fmt --check build.zig build.zig.zon src examples
for o in Debug ReleaseSafe ReleaseFast; do step zig build test -Doptimize=$o; done
popd >/dev/null || exit 2

# trace-ci.yml, job `tracegen` (its formatting and lints run on Ubuntu only).
pushd benchmarks/scripts/tracegen >/dev/null || exit 2
step cargo +stable run -q --release -- verify
popd >/dev/null || exit 2

# trace-ci.yml, job `parity`: every trace replays to its record on both ports, and every
# rejected trace is refused with its committed message.
echo "=== the trace corpus on both ports"
(cd Rust && cargo +stable build -q --release --example replay --features trace) || fail "the Rust replayer's build"
(cd Zig && zig build replay -Doptimize=ReleaseSafe -- ../examples/traces/handwritten/grammar-example.trace > /dev/null) \
  || fail "the Zig replayer's build"
for t in examples/traces/handwritten/*.trace examples/traces/generated/*.trace; do
  r="${t%.trace}.record"
  Rust/target/release/examples/replay "$t" > "$OUT/rust.out" || fail "orisnik's replay of $t"
  (cd Zig && zig build replay -Doptimize=ReleaseSafe -- "../$t") > "$OUT/zig.out" || fail "orisnitsa's replay of $t"
  for port in rust zig; do
    cmp -s "$OUT/$port.out" "$r" || { fail "the $port record of $t"; diff "$r" "$OUT/$port.out" | head -20; }
  done
done
for t in examples/traces/rejected/*.trace; do
  exp="$(cat "${t%.trace}.expected")"
  for port in rust zig; do
    if [ "$port" = rust ]; then
      Rust/target/release/examples/replay "$t" > "$OUT/out.txt" 2> "$OUT/err.txt"; code=$?
    else
      (cd Zig && zig build replay -Doptimize=ReleaseSafe -- "../$t" > "$OUT/out.txt" 2> "$OUT/err.txt"); code=$?
    fi
    msg="$(grep -E '^replay: ' "$OUT/err.txt" | sed -E 's/^replay: [^:]*\.trace: //')"
    if [ "$code" = 0 ] || [ -s "$OUT/out.txt" ] || [ "$msg" != "$exp" ]; then
      fail "$port's refusal of $t (exit $code, message: $(echo "$msg" | tr '\n' ' '); expected: $exp)"
    fi
  done
done

# c-abi-ci.yml, job `smoke-test`.
echo "=== the C-ABI smoke test"
{ diff include/oris.h Rust/include/oris.h && diff include/oris.h Zig/include/oris.h; } || fail "the vendored oris.h copies"
if (cd Rust && cargo +stable build -q --release) && (cd Zig && zig build); then
  if ! { cp Rust/target/release/liborisnik.dylib Zig/zig-out/lib/liborisnitsa.dylib "$OUT/" \
    && zig cc -Iinclude tests/c-abi/smoke.c -LRust/target/release -lorisnik -o "$OUT/smoke_rust" \
    && zig cc -Iinclude tests/c-abi/smoke.c -LZig/zig-out/lib -lorisnitsa -o "$OUT/smoke_zig" \
    && (cd "$OUT" && DYLD_LIBRARY_PATH="$OUT" ./smoke_rust && DYLD_LIBRARY_PATH="$OUT" ./smoke_zig); }; then
    fail "the C-ABI smoke test"
  fi
else
  fail "the C-ABI builds"
fi

echo
if [ ${#FAILED[@]} = 0 ]; then
  echo "ALL MACOS CHECKS PASSED ($(git rev-parse --short HEAD))"
else
  echo "${#FAILED[@]} MACOS CHECKS FAILED ($(git rev-parse --short HEAD)):"
  printf '  %s\n' "${FAILED[@]}"
  printf '%s\n' "${FAILED[@]}" > "$OUT/failed"
fi
touch "$OUT/done"
} 2>&1 | tee "$LOG"

# The block above runs in a subshell (it is piped): an exit in it ends only the block.
if [ ! -f "$OUT/done" ]; then
  echo "The checks stopped before the end (see $LOG): no status posted."
  exit 2
fi

NFAILED=0
[ -f "$OUT/failed" ] && NFAILED=$(wc -l < "$OUT/failed" | tr -d ' ')
if [ $POST = 1 ]; then
  if [ -n "$(git status --porcelain)" ]; then
    echo "The run changed the work tree (git status in $DIR): no status posted."
    exit 1
  fi
  if [ "$NFAILED" = 0 ]; then
    state=success; desc="All checks passed on $MACHINE"
  else
    state=failure; desc="$NFAILED failed on $MACHINE, first: $(head -1 "$OUT/failed")"
  fi
  # GitHub keeps at most 140 characters of a status description.
  if ! gh api -X POST "repos/PCfVW/oris/statuses/$SHA" -f state="$state" \
      -f context="macOS (local)" -f description="${desc:0:140}" >/dev/null; then
    echo "Posting the status failed."; exit 1
  fi
  echo "Posted macOS (local): $state on $SHA."
fi
[ "$NFAILED" = 0 ]
