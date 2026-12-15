#!/bin/sh
# Run from any directory in a checkout that includes the three Lean packages.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../FrodoSecurity"
case "${1-}" in
  --cache) cache=yes ;;
  '') cache=no ;;
  *) echo "Usage: sh check.sh [--cache]" >&2; exit 2 ;;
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
lake build SecurityProofs.Claims.GHS SecurityProofs.GHSFrodo.Audit
lake env lean SecurityProofs/Claims/GHS.lean
lake env lean SecurityProofs/GHSFrodo/Audit.lean
lake env lean --run "$here/Replay.lean" "$here/modules.txt"
sh "$here/check-selector.sh"
python3 -B "$here/test_example.py"
