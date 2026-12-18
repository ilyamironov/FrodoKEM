#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean -R MultiTarget/lean -o "$out/ClassicalTable.olean" MultiTarget/lean/ClassicalTable.lean
printf '%s\n' ClassicalTable > "$out/modules.txt"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --run Tests/ReleaseAxioms.lean "$out/modules.txt"
lean --run Tests/ReleaseStatements.lean "$out/modules.txt" Tests/claims/classical.txt
