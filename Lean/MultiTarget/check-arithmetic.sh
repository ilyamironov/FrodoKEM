#!/bin/sh
# Inspect four scalar modules without compiling the security game libraries.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../FrodoSecurity"
set -f
modules="ClassicalTable ReleaseChallenges ReleaseCoefficients ReleaseQuantum"
case "$#" in
  0) ;;
  1) test "$1" = --cache || { echo "Usage: $0 [--cache]" >&2; exit 2; }
     deps=$(for name in $modules; do
       sed -nE 's/^import +(Mathlib\.[A-Za-z0-9_.]+).*/\1/p' "$here/lean/$name.lean"
     done | LC_ALL=C sort -u)
     test -n "$deps"
     lake exe cache get $deps ;;
  *) echo "Usage: $0 [--cache]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env sh -eu -s -- "$here" "$out" $modules <<'CHECK'
here=$1
out=$2
shift 2
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
for name do
  echo "Checking $name"
  lean -j1 -R "$here/lean" -o "$out/$name.olean" "$here/lean/$name.lean"
  printf '%s\n' "$name" >> "$out/modules.txt"
done
cat > "$out/Inspect.lean" <<'LEAN'
import ClassicalTable
import ReleaseQuantum
open Frodo.Security
#print ClassicalTable.loss
#print ClassicalTable.Cell
#check ClassicalTable.publicChoice976
#print ReleaseQuantum.kappa
#print ReleaseQuantum.guess
#print ReleaseQuantum.expanded
#check ReleaseQuantum.quantum_compact
LEAN
lean "$out/Inspect.lean"
lean --run ../GHS25/Replay.lean "$out/modules.txt"
echo 'Scope: classical table arithmetic and quantum scalar simplification only.'
echo 'The game reductions, sharper phase estimate and numerical premises require separate checks.'
CHECK
