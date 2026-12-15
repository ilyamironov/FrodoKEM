#!/bin/sh
# Build and replay the selector add-on independently of the report files.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../FrodoSecurity"
case "${1-}" in
  --cache) cache=yes ;;
  '') cache=no ;;
  *) echo "Usage: sh check-selector.sh [--cache]" >&2; exit 2 ;;
esac
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.36.0,"*) ;;
  *) echo "Use the repository's Lean 4.36.0 toolchain." >&2; exit 1 ;;
esac
if test "$cache" = yes; then
  (
    set -f
    lake exe cache get $(LC_ALL=C sort -u "$here/mathlib-modules.txt" "$here/selector-mathlib.txt")
  )
fi
# The source tree, audit imports and replay list must agree exactly.
for src in Selector/*.lean; do
  mod=${src%.lean}
  printf 'Selector.%s\n' "${mod#Selector/}"
done | LC_ALL=C sort | diff -u "$here/selector-modules.txt" -
sed -n 's/^import \(Selector\..*\)$/\1/p' Selector.lean | LC_ALL=C sort | diff -u "$here/selector-modules.txt" -
lake build Selector
lake env lean Selector.lean
lake env lean --run "$here/Replay.lean" "$here/selector-modules.txt"
