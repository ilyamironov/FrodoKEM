#!/bin/sh
# Shared by the proof and publication checks. Python and C++ run outside Lean.
set -eu
cd "$(dirname "$0")"
python3 -B -c 'import sys; sys.exit(0 if __debug__ else "Unset PYTHONOPTIMIZE to check the tables.")'
python3 -B test_bounds.py
python3 -B one_shift/check.py
python3 -B bounds.py --check --tex
python3 -B ../Tests/classical_crosscheck.py
