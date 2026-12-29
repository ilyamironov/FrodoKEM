#!/bin/sh
# Numerical, publication and C checks for reviewers without a Lean installation.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -B -c 'import sys; sys.exit(0 if __debug__ else "Unset PYTHONOPTIMIZE to run the evidence checks.")'
printf '\n%s\n' 'C snapshot, checkout comparison and test fixtures'
(
    cd FactoredFrodo
    python3 CRef_to_Lean/check-source.py
    python3 Tests/source_scope.py
    python3 CRef_to_Lean/caller-heap/extract.py
    python3 CRef_to_Lean/api-c/wrapper.py
    python3 CRef_to_Lean/kat/compare.py --all --cc gcc --check-alignment --compare-checkout
)
printf '\n%s\n' 'MultiTarget numerical premises, publication checks and negative controls'
sh MultiTarget/check-numerics.sh
python3 FrodoSecurity/Numerics/FailureBounds.py
(cd MultiTarget && python3 -m unittest test_pdf)
python3 MultiTarget/check_pdf.py
printf '\n%s\n' 'GHS25 numerical checks, negative controls and rendered summary'
(
    cd GHS25
    python3 -m unittest test_example test_classical
    python3 check_tables.py
    python3 check_pdf.py
)
printf '\n%s\n' 'Evidence checks passed. See the checkout differences above.' \
    'This command does not run Lean, verify the checkout C against the model or bound total CPA costs.'
