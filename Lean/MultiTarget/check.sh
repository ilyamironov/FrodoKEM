#!/bin/sh
# Check the multi-target reductions against the sibling Lean packages.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$root/../FrodoSecurity"
case "$#" in
  0) scope=all; deps=$(cat "$root/dependencies.txt") ;;
  1) test "$1" = --resources || exit 2
     scope=resources; deps=$(python3 -B "$root/verify.py" --resources --dependencies) ;;
  *) echo "Usage: sh Lean/MultiTarget/check.sh [--resources]" >&2; exit 2 ;;
esac
set -f
set --
for name in $deps; do set -- "$@" "+$name"; done
lake build "$@"
python3 -B "$root/resources/test_count.py"
if [ "$scope" = resources ]; then
    lake env python3 -B "$root/verify.py" --resources
else
    lake env python3 -B "$root/verify.py"
    sh "$root/check-numerics.sh"
fi
