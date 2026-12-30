#!/bin/sh
# Run from any directory. The two GHS25 entry points select narrower checks.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/FrodoSecurity"
export PYTHONDONTWRITEBYTECODE=1
scope=all
cache=no
for arg do
  case "$arg" in
    --cache) cache=yes ;;
    --ghs25) scope=ghs25 ;;
    --selector-only) scope=selector ;;
    *) echo "Usage: sh Lean/check.sh [--cache] [--ghs25 | --selector-only]" >&2; exit 2 ;;
  esac
done
python3 -B -c 'import sys; sys.exit(0 if __debug__ else "Unset PYTHONOPTIMIZE to run the release checks.")'
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.36.0,"*) ;;
  *) echo "Use the repository's Lean 4.36.0 toolchain." >&2; exit 1 ;;
esac
python3 -B Tests/review_dependencies.py --inventory
if test "$cache" = yes; then
  (
    set -f
    if test "$scope" = all; then
      # Include the lattice, classical and Figure 5 imports outside GHS25.
      deps=$(find . ../VCVioCore ../FactoredFrodo ../MultiTarget/lean ../MultiTarget/resources -name .lake -prune -o -name '*.lean' \
        -exec sed -nE 's/^(public |meta )*import +((Mathlib|Batteries)\.[A-Za-z0-9_.]+).*/\2/p' {} + | LC_ALL=C sort -u)
    else
      deps=$(LC_ALL=C sort -u ../GHS25/mathlib-modules.txt ../GHS25/selector-mathlib.txt)
    fi
    test -n "$deps"
    lake exe cache get $deps
  )
fi

replay() {
  lake env lean --run ../GHS25/Replay.lean "$1"
}

case "$scope" in
  all)
    sh ../FactoredFrodo/check.sh
    python3 -B ../Tests/replay_regression.py
    lake build
    lake env lean Tests/AuditAllDeclarations.lean
    lake env lean Tests/StatementAudit.lean
    lake env lean Tests/LatticeBlockCompatibility.lean
    lake env lean Tests/ModelCompatibility.lean
    tmp=$(mktemp -d)
    trap 'rm -f "$tmp/dependencies.tsv" "$tmp/modules.txt"; rmdir "$tmp"' EXIT
    export FRODO_AUDIT_DEPS_OUT="$tmp/dependencies.tsv"
    lake env lean Tests/DeclarationDependencies.lean
    python3 -B Tests/review_dependencies.py "$FRODO_AUDIT_DEPS_OUT" --modules-out "$tmp/modules.txt"
    lake env lean --run ../Tests/ReleaseStatements.lean "$tmp/modules.txt" ../Tests/claims/frodo.txt
    replay "$tmp/modules.txt"
    sh ../MultiTarget/check.sh
    if test "$cache" = yes; then
      FRODO_RELEASE_CHECK=1 sh ../ExplicitRejection/check.sh --cache
    else
      FRODO_RELEASE_CHECK=1 sh ../ExplicitRejection/check.sh
    fi
    python3 -B Numerics/CheckedNumerics.py
    python3 -B Numerics/FailureBounds.py --python
    ;;
  ghs25)
    lake build SecurityProofs.Claims.GHS SecurityProofs.GHSFrodo.Audit Selector
    replay ../GHS25/modules.txt
    replay ../GHS25/selector-modules.txt
    ;;
  selector)
    lake build Selector
    replay ../GHS25/selector-modules.txt
    exit 0
    ;;
esac

cd ../GHS25
# The test suite runs Correctness/check.py once for the integer certificates.
python3 -B -m unittest test_example test_classical
python3 -B check_tables.py
