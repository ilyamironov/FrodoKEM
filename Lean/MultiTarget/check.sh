#!/bin/sh
# Check the multi-target reductions against the sibling Lean packages.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$root/../FrodoSecurity"
set --
while IFS= read -r name || [ -n "$name" ]; do
    if [ -n "$name" ]; then set -- "$@" "+$name"; fi
done < "$root/dependencies.txt"
lake build "$@"
lake env python3 -B "$root/verify.py"
(cd "$root" && python3 -B bounds.py --check --tex)
python3 -B "$root/../Tests/classical_crosscheck.py"
