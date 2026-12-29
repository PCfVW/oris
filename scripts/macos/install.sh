#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# Installs what scripts/macos/check.sh (the macOS CI legs) needs, on Apple Silicon: Xcode
# Command Line Tools, Rust (stable + 1.85, with clippy and rustfmt) and Zig 0.16.0 (the version
# zig-ci.yml pins). Idempotent. GitHub's CLI (gh), for check.sh's status and pending.sh, is not
# installed here: install it and run `gh auth login` once (see README.md).
# Zig URL and SHA-256 taken from https://ziglang.org/download/index.json on 2026-12-21.
set -euo pipefail

ZIG_VERSION="0.16.0"
ZIG_URL="https://ziglang.org/download/${ZIG_VERSION}/zig-aarch64-macos-${ZIG_VERSION}.tar.xz"
ZIG_SHA256="b23d70deaa879b5c2d486ed3316f7eaa53e84acf6fc9cc747de152450d401489"
ZIG_HOME="$HOME/.local/zig-${ZIG_VERSION}"
BIN="$HOME/.local/bin"

say() { printf '\n==> %s\n' "$*"; }

[ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] || { echo "This script is for Apple Silicon macOS."; exit 1; }

# 1. Xcode Command Line Tools (git, clang, the system linker).
say "Xcode Command Line Tools"
if xcode-select -p >/dev/null 2>&1; then
  echo "already installed at $(xcode-select -p)"
else
  xcode-select --install || true
  echo "A dialog has opened: click Install and wait for it to finish (several minutes)."
  until xcode-select -p >/dev/null 2>&1; do sleep 10; done
  echo "installed"
fi

# 2. Rust, through rustup.
say "Rust"
if ! command -v rustup >/dev/null 2>&1 && [ ! -x "$HOME/.cargo/bin/rustup" ]; then
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
    | sh -s -- -y --profile minimal --default-toolchain stable -c clippy -c rustfmt
fi
# shellcheck disable=SC1091
source "$HOME/.cargo/env"
rustup toolchain install stable --profile minimal -c clippy -c rustfmt
rustup toolchain install 1.85 --profile minimal -c clippy -c rustfmt
rustup default stable

# 3. Zig, from the official tarball, verified against its published SHA-256.
say "Zig ${ZIG_VERSION}"
if [ -x "$ZIG_HOME/zig" ]; then
  echo "already installed at $ZIG_HOME"
else
  tmp="$(mktemp -d)"
  curl -fL --proto '=https' --tlsv1.2 -o "$tmp/zig.tar.xz" "$ZIG_URL"
  echo "${ZIG_SHA256}  $tmp/zig.tar.xz" | shasum -a 256 -c -
  mkdir -p "$ZIG_HOME"
  tar -xJf "$tmp/zig.tar.xz" -C "$ZIG_HOME" --strip-components=1
  rm -rf "$tmp"
fi
mkdir -p "$BIN"
ln -sf "$ZIG_HOME/zig" "$BIN/zig"

# 4. PATH, for this shell and future ones (zsh is macOS's default shell).
say "PATH"
for rc in "$HOME/.zprofile" "$HOME/.bash_profile"; do
  touch "$rc"
  # The rc file gets the literal $HOME, expanded when it is sourced.
  # shellcheck disable=SC2016
  grep -q 'HOME/.local/bin' "$rc" || echo 'export PATH="$HOME/.local/bin:$PATH"' >> "$rc"
  # shellcheck disable=SC2016
  grep -q '.cargo/env' "$rc" || echo '. "$HOME/.cargo/env"' >> "$rc"
done
export PATH="$BIN:$PATH"

# 5. Check.
say "Versions"
git --version
rustc +stable --version
rustc +1.85 --version
cargo clippy --version
zig version
[ "$(zig version)" = "$ZIG_VERSION" ] || { echo "unexpected Zig version"; exit 1; }
echo
echo "Done. Open a new Terminal window (or run: source ~/.zprofile) before using these tools."
