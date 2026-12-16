#!/bin/sh
# Run from any directory. Pass --cache to fetch the required Mathlib modules.
set -eu
cd "$(dirname "$0")"
case "$#" in
  0) cache=no ;;
  1) if [ "$1" = --cache ]; then cache=yes; else cache=invalid; fi ;;
  *) cache=invalid ;;
esac
if [ "$cache" = invalid ]; then
  echo "Usage: ./check.sh [--cache]" >&2
  exit 2
fi

lean --version
if [ "$cache" = yes ]; then
  deps=$(sed -nE 's/^import +(Mathlib\.[A-Za-z0-9_.]+).*/\1/p' FO.lean FO/*.lean | LC_ALL=C sort -u)
  test -n "$deps"
  # Each module name is one argument to the Mathlib cache client.
  lake exe cache get $deps
fi
lake --wfail build FO
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
