# Building the FrodoKEM proofs

Keep [FactoredFrodo](FactoredFrodo/README.md), [FrodoSecurity](FrodoSecurity/README.md) and [VCVioCore](VCVioCore/ATTRIBUTION.md) together under `Lean/`. The full check reads the official vector from `FrodoKEM/KAT/` in the same checkout. The projects pin Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The [VCVio reuse map](VCVIO-REUSE.md) describes the vendored interfaces.

## Check the published evidence without Lean

On x86-64 Linux, use Python 3.11 or later in a virtual environment with Git, GCC, a C++17 compiler, GMP development headers and Poppler's `pdftotext`. The following commands run from the repository root.

~~~sh
python3 -m pip install pycparser python-flint PyMuPDF pypdf
sh Lean/check-evidence.sh
~~~

The [review guide](VERIFICATION.md) explains the expected checkout differences. This command compares the snapshot with the checkout, checks the extractions and compares the two scalar builds on all twelve count-0 vectors, runs the numerical programs and tests selected rendered tables in the two papers. It runs mutation tests against temporary files or in-memory data. It does not build Lean. A test of source identity is available separately with `--require-match`.

## Complete Lean check

From the checkout root, run

~~~sh
sh Lean/check.sh --cache
~~~

The script checks FactoredFrodo, FrodoSecurity with VCVioCore, MultiTarget and ExplicitRejection. It checks the C refinements and import boundaries, the [declaration inventories, named reductions and axioms](LEAN-AUDIT.md), model and lattice compatibility, and the dependency graph. It replays the library declarations in the Lean kernel and checks the numerical bounds. A clean dependency review prints no private-deletion candidates. The script rejects optimized Python because some checks use assertions. The rendered PDFs and compiled C test vectors are checked separately by `check-evidence.sh`.

Use Python 3.11 or later, `pycparser`, `python-flint`, Git, a C preprocessor and a C++17 compiler. Omit `--cache` if the Mathlib imports are already available. The cache option fetches the dependencies of the modules imported by the packages. The [native evidence replay](FactoredFrodo/CRef_to_Lean/native-evidence/README.md) has separate historical toolchain and solver prerequisites.

## Focused checks

The [multi-target reductions](MultiTarget/README.md) and [explicit-rejection package](ExplicitRejection/README.md) can also be checked separately. Both use the same Lean and Mathlib versions. The `--ghs25` and `--selector-only` options still run narrower checks.

Run these commands from the checkout root as needed.

| Command | Coverage |
| --- | --- |
| `sh Lean/MultiTarget/check-arithmetic.sh --cache` | Print the classical cell definition and quantum scalar hypotheses, then replay the four arithmetic modules without building the game libraries |
| `sh Lean/MultiTarget/check.sh --resources` | Compile, audit and replay [CPA resource proofs](MultiTarget/resources/README.md) and local imports, and test the calculator |
| `python3 -B Lean/MultiTarget/resources/count.py --all` | Report calls, comparisons, work counts and dense tape widths for Table 4 |
| `sh Lean/MultiTarget/check.sh` | Compile and replay the [multi-target CCA bounds](MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf), audit their statements and axioms, and check the tables |
| `sh Lean/ExplicitRejection/check.sh --cache` | Build FO, audit the named compilers and replay the standalone library |
| `python3 -B Lean/Tests/replay_regression.py` | Compile positive and negative audit fixtures with Lean alone |
| `python3 -B Lean/MultiTarget/bounds.py --check --tex` | Recompute the statistical and earlier frequency bounds and compare selected Lean literals, TeX and CSV |
| `sh Lean/MultiTarget/check-numerics.sh` | Check the current one-shift inputs, previous frequency calculation, classical cross-check, tables and negative controls |
| `python3 -B Lean/MultiTarget/check_pdf.py` | Compare rendered Tables 1, 3 and 4 with the expected coefficients, profiles and computed rows |
| `sh Lean/FactoredFrodo/check.sh` | Algorithm and byte-level refinement, C extraction checks, test vectors and NIST FrodoKEM-640-SHAKE count 0 |
| `sh Lean/GHS25/check.sh --cache` | Classical and quantum GHS25 proofs, both kernel replays and numerical tests |
| `sh Lean/GHS25/check-selector.sh --cache` | Classical explicit rejection, public selection and shared expansion, including the one-key filter |
| `(cd Lean/FrodoSecurity && lake build)` | The default targets `FrodoSecurityClaims` and `Selector` |
| `(cd Lean/FrodoSecurity && lake env lean Tests/StatementAudit.lean)` | After building, walk the axiom dependencies directly and check the reduction statements |
| `(cd Lean/FrodoSecurity && python3 -B Tests/review_dependencies.py --inventory)` | Compare the source trees, audit inventories and selector replay manifest without building Lean |

For the security statements, start with the [annotated FrodoKEM paper](FrodoKEM-annotated-claims.pdf), [claim index](FrodoSecurity/SECURITY-CLAIMS.md) or [GHS25 comparison](GHS25/GHS25.pdf). The two reports have separate rebuild instructions in [VerificationNotes](VerificationNotes/README.md) and [GHS25](GHS25/README.md).
