#!/usr/bin/env bash
# SPDX-License-Identifier: MIT OR Apache-2.0
# Lists what still waits for a macOS check (check.sh), from the "macOS (local)" commit statuses on
# GitHub: main, when its tip has none (with how many commits back the last one with a "success"
# is), and every open pull request whose head has none. It prints the check.sh command for each.
# A commit whose status is "failure" is listed too, as failed. Reads only; needs gh, logged in.
# Runs anywhere gh does, the Mac not required.
#
# Usage: scripts/macos/pending.sh
set -uo pipefail

REPO=PCfVW/oris
CONTEXT="macOS (local)"

# The state of $CONTEXT on a commit (success, failure, pending), or "none".
state() {
  local s
  s="$(gh api "repos/$REPO/commits/$1/status" \
    --jq ".statuses[] | select(.context == \"$CONTEXT\") | .state")" || return 1
  echo "${s:-none}"
}

gh auth status >/dev/null 2>&1 || { echo "gh is missing or not logged in: run 'gh auth login'."; exit 2; }

n=0
found=""
tip=""
tipstate=""
shas="$(gh api "repos/$REPO/commits?sha=main&per_page=50" --jq '.[].sha')" || exit 2
[ -n "$shas" ] || { echo "GitHub listed no commit on main."; exit 2; }
for sha in $shas; do
  [ -n "$tip" ] || tip="$sha"
  st="$(state "$sha")" || exit 2
  if [ "$st" = success ]; then found="$sha"; break; fi
  [ "$n" = 0 ] && tipstate="$st"
  n=$((n + 1))
done
if [ "$n" = 0 ]; then
  echo "main (${tip:0:7}): checked, success."
else
  if [ -n "$found" ]; then
    since="$n commits since the last success (${found:0:7})"
  else
    since="no success among its last 50 commits"
  fi
  echo "main (${tip:0:7}): ${tipstate:-none} on its tip, $since."
  echo "  scripts/macos/check.sh main"
fi

prs="$(gh pr list --repo "$REPO" --state open --json number,headRefOid,title \
  --jq '.[] | "\(.number)\t\(.headRefOid)\t\(.title)"')" || exit 2
while IFS=$'\t' read -r num sha title; do
  [ -n "$num" ] || continue
  st="$(state "$sha")" || exit 2
  [ "$st" = success ] && continue
  echo "#$num ${sha:0:7} ($st): $title"
  echo "  scripts/macos/check.sh pr/$num"
done <<< "$prs"
