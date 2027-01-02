# Multi-target security of FrodoKEM

The [paper](FrodoKEM-CCA-CPA-theorems.pdf) bounds the chosen-ciphertext advantage against salted FrodoKEM with implicit rejection. It uses the notation of [FrodoKEM, Tables 1–3](https://doi.org/10.62056/ayivom2hd). The [LaTeX source](FrodoKEM-CCA-CPA-theorems.tex) is self-contained. The [proof notes](PublicOracles.md) give additional derivations. The [one-shift proof guide](one_shift/README.md) covers Section 5 and Appendix A. The [CSV](FrodoKEM-bounds.csv) lists the query counts, failure inputs and additive loss for each comparison.

**How to read a result.** The paper uses twice the absolute win bias, at most $1$. Table 4 reports $x$ such that the additive loss is at most $2^{-x}$. The rest of the bound is $\lambda$ times the advantage of the particular multi-target FrodoPKE test. See the [worked example](../VERIFICATION.md#what-would-make-the-bound-useful) and [CPA time and storage bounds](resources/README.md). The [polynomial preservation theorems](resources/Polynomial.md) use shared expansion access, a classical cache and a sparse quantum seed database. The [indexed classical test](resources/Indexed.md) maintains the least matching address for each user and ciphertext. Its [joint theorem](resources/IndexJoint.lean) includes time, storage and primitive costs. The [quantum compiler](resources/MonitorCost.lean) derives one-pass correctness and costs from the supplied component programs and primitive prices. For [uniform oracle circuits](resources/Uniform.md), Lean derives the primitive costs and bounds both readout modes. The theorem requires a reversible presentation matching the measured source. The [finite compiler](resources/MatHeaderMonitor.lean) supplies it for a fixed source with work gates, header operations, shared expansion and challenges. The [full adaptive monitor](resources/MatrixAccess.md) uses shared matrix rows, exhaustive table loading and exact controlled rotations. The [structural compiler](resources/Structural.md) supplies exact finite gates and proves correspondence for every adaptive source at each size. One schedule suffices for fixed dimensions and an arbitrary fixed adaptive program. With the public matrix interface, the [indexed compiler](resources/Pulse.md) gives one polynomial schedule for every uniform adaptive family at fixed profile, including setup and primitive costs. A [three-instruction example](resources/PhysWitnessFinal.lean) precludes one schedule for arbitrary hidden generators in the full language. The [adaptive translation and reversible arithmetic](resources/Adaptive.md) verify the reference program, emitted cursor and scalar gates, and the coherent selection rule. The dense reference formulas remain available for comparison.

## Formal verification

[OnePassJoint.lean](lean/OnePassJoint.lean) proves the one-pass row of (6) from the joint games. `publicCCA_onePass32` gives the displayed bound for $t\ge 2^{26}$ and $N\le t^2$. For arbitrary budgets, `publicCCA_onePass` includes the correction for $N>t^2$ and uses $100$ for $t<2^{26}$. The [proof notes](PublicOracles.md#quantum-bound) trace the argument through the games. This proof supersedes the verification remark in the paper.

| Paper | What to check |
| --- | --- |
| Section 2, construction and games | [Profile.lean](../FrodoSecurity/SecurityProofs/Figure5/Profile.lean) connects key generation, encapsulation and decapsulation to the byte algorithms. [Games.lean](../FrodoSecurity/SecurityProofs/Shared/Games.lean) defines the classical games. [PublicSource.lean](lean/PublicSource.lean) evaluates the quantum adversary at the challenger's table. The paper labels the real CCA branch $b=0$. Reversing the labels in the quantum game leaves the absolute difference unchanged. |
| Section 2.4, public-key correctness and (3) | [PublicTGame.lean](lean/PublicTGame.lean) permits a choice of user and message. [ExpansionFailure.lean](../FrodoSecurity/SecurityProofs/Figure5/ExpansionFailure.lean) relates the failure event to the noise. [ExpansionLaw.lean](../FrodoSecurity/SecurityProofs/Figure5/ExpansionLaw.lean) bounds its probability. [PublicWorst.lean](lean/PublicWorst.lean) transfers an independent-key maximum to the shared table, allowing repeated key seeds. |
| Section 3, classical reduction (5) | [cca_shared_weighted](../FrodoSecurity/SecurityProofs/Figure5/WeightCCA.lean) bounds the full loss. [weighted_table](../FrodoSecurity/Selector/FigureIdentity.lean) identifies the normalized visit weights for a positive query budget. The notes treat the zero budget separately. [classical_compact_of_overhead](lean/ReleaseClassical.lean) derives the compact expression from the full overlap terms and the component bounds. [cca_joint_compact](lean/ClassicalCompact.lean) applies it to the joint game given the visit bound. The [overlap test](../FrodoSecurity/SecurityProofs/Figure5/ResidualCPA.lean) checks repeated challenge inputs and public matches at $G_2$. Queries to $F$ contribute separately. |
| Section 4, quantum reduction (6) | [publicCCA_joint](lean/PublicJoint.lean) gives both original bounds with the same selector. [OnePassSigned.lean](lean/OnePassSigned.lean) applies the phase factor $5/3$ to the compiled monitor. [OnePassGames.lean](lean/OnePassGames.lean) retains the sign of the CPA difference through the game comparisons. [publicCCA_onePass_sharp](lean/OnePassJoint.lean) preserves the CPA multiplier $5t/3$ before relaxing it to $2t$. |
| Section 4, constants and range of (6) | [quantum_compact](lean/ReleaseQuantum.lean) collects the loss terms for either mode. [OnePassProfile.lean](lean/OnePassProfile.lean) discharges its one-pass premises for all three standard salted profiles using the expanded bound proved in [OnePassJoint.lean](lean/OnePassJoint.lean). |
| Sections 4–5, expansion queries | [PublicProgram.lean](lean/PublicProgram.lean) counts queries on each path. [PublicXor.lean](lean/PublicXor.lean) allows a superposition over both domains. [PublicPrefixAverage.lean](lean/PublicPrefixAverage.lean) proves that the selector inherits the budget of one forward prefix. |
| Section 5, DLWE and (9) | [ShiftClassical.lean](lean/ShiftClassical.lean) bounds the normalized visits of the classical simulation. [ShiftPublic.lean](lean/ShiftPublic.lean) proves `publicMessage_oneShift` for coherent access. Both use the same one-column reduction. |
| Section 5, change of measure | [ShiftMoment.lean](lean/ShiftMoment.lean) proves (10). [Response.lean](../FrodoSecurity/Selector/Response.lean) uses the column coordinates $(e,-x)$, hence the response shift $\Delta_1-A\Delta_2$. [StandardDLWE.lean](lean/StandardDLWE.lean) embeds one normal-form column. |
| Section 6, quantum comparison | [EqualJoint.lean](lean/EqualJoint.lean) uses the full bounds. `joint640` gives a lower bound on the loss expression. `jointSingle976` and `jointSingle1344` use the single-user error bounds. `joint976` and `joint1344` take the indicated worst-user or public-selection failure bounds as hypotheses. |

### Section 5 without the roots-of-unity filter

The paper's [one-shift proof](one_shift/README.md) uses the same games and one normal-form challenge column as the earlier frequency argument, but a **different distinguisher**. [ShiftColumn.lean](lean/ShiftColumn.lean) defines the test, [ShiftMoment.lean](lean/ShiftMoment.lean) proves the change of measure, and [ShiftComparison.lean](lean/ShiftComparison.lean) gives the game-level corollaries. They preserve the public-choice inputs 137.35, 198.27 and 250.14 under a gap at most $2^{-33}$ **for that test** and explicit, independently checked numerical premises. The statistical column is unchanged.

`sh check.sh` compiles and replays these proofs, including the soundness of the finite recurrence. It then runs [check-numerics.sh](check-numerics.sh), including the separate C++17 and `python-flint` computation for all three profiles. Executing the recurrence outside Lean leaves its numerical output as a premise of the Lean corollaries.

### Classical comparisons

[ClassicalCompact.lean](lean/ClassicalCompact.lean) derives the compact loss for the actual joint game from `cca_shared_weighted`, including the duplicate-key and spread estimates. [ClassicalRows.lean](lean/ClassicalRows.lean) provides the statistical and uniform-matrix routes to the same `profileTest`. [ClassicalTable.lean](lean/ClassicalTable.lean) checks the arithmetic of all 18 classical entries. [ClassicalComparison.lean](lean/ClassicalComparison.lean) instantiates the single-user and statistical cells in `Comparison.single_bits` and `Comparison.statistical_bits`. [ShiftComparison.lean](lean/ShiftComparison.lean) instantiates the computational cells in `classicalCCA_oneShift_bits`.

| Table 4 | Statistical input | Computational input |
|---|---|---|
| One user, either cap | `classicalWorst_one` and the single-user failure bound | Same, no DLWE premise |
| 640, 976 and 1344, $2^{32}$ users | `classicalWorst` at most $2^{-118.032}$, $2^{-175.928}$ or $2^{-227.399}$ | [Appendix A inputs](lean/ShiftCertificate.lean) and the induced one-shift gap at most $2^{-33}$ |

`classicalOneShiftGap` samples the matrix table independently of the seed map, plants a uniform column challenge, and averages before taking the absolute value. The transfer uses the classical read bound, not the quadratic quantum charge. The existing `MultiTarget640.classicalCCA` is a **different** result: its alternative premise is a selection bound or a **fixed-generator seeded** gap at most $2^{-32}$. Do not substitute it for the uniform-matrix result. Names beginning with `gauss` in the shared game library refer to the joint setup and row cover; the sampler here is Table 3 throughout.

### Quantum 640 at smaller query limits

[MultiTarget640.quantumCCA](lean/Frodo640Theorems.lean) now takes `A : Table p → Parallel.Strategy ...`. It uses the actual public expansion table for the adversary, the CPA tests and `publicChooser`. For $Q=3·2^{32}$ and $q_D=2^{32}$ a separate, smaller-budget comparison gives a statistical loss bound of $2^{-35.53}$. A public selector rate at most $2^{-134}$ gives $2^{-54.99}$ or $2^{-52.58}$. `quantumCCA_dlwe` obtains these conditional bounds with a sampled matrix oracle, counted access to the key table and gap at most $2^{-33}$. **Table 4 uses much larger budgets and still has dashes for 640.**

Callers of the old theorem can use `quantumCCA_restricted`. It and the older `measuredAdv` results (`end_to_end`, `union_bound`, `selection_end_to_end`, `cca_selFail`, `table4_640`, `statistical_640`, `selected_640`, `selected_dlwe_640`, `selected_weak_640`) do not give the source adversary a T port. Their seeded-column hypothesis does not carry over to the public game.

### Inputs to the comparison

* In each cell $x$, the additive loss is at most $2^{-x}$. The corresponding chosen-plaintext advantage must be evaluated at the cost of that reduction. A dash means the displayed bound is vacuous. For FrodoKEM-640 the one-pass term alone reaches 512 at the stated query limits.
* The statistical column uses no hardness assumption. The [worst-user calculation](../GHS25/Correctness/correctness.py) bounds the expected maximum for independent noise and accounts for the shared encryption table. The scripts check these numerical inputs for all three profiles.
* For $u=2^{32}$, the computational column assumes an absolute normal-form DLWE advantage at most $2^{-33}$ for the induced one-shift test on $n$ samples with the FrodoKEM error law. A bound for the old frequency mixture alone does not imply this assumption. For a single user both columns use the single-user bound.
* For the earlier frequency argument, [the Lean certificate](../FrodoSecurity/Selector/CertProof.lean) and [the numerical script](../GHS25/Correctness/selector.py) use different cutoffs for 640. These remain available for comparison. Neither is the certificate in Appendix A.
* The statistical result and the CCA reductions allow a fixed matrix generator. The DLWE step uses the ideal matrix oracle in Section 5. [publicCCA_shake](lean/PublicEnd.lean) treats SHAKE as a row random oracle for the earlier frequency argument. The optional AES ideal-cipher and uniform-secret variants are written arguments in [the proof notes](PublicOracles.md#matrix-generation-and-the-dlwe-convention). The attack-cost figures in Table 2 are published estimates. They supply no numerical DLWE advantage bound or security guarantee for a fixed implementation.

## Reproducing the tables

From `Lean/MultiTarget` run the following commands with the [review dependencies](../BUILD.md#check-the-published-evidence-without-lean).

~~~sh
sh check-numerics.sh
python3 -B ../FrodoSecurity/Numerics/FailureBounds.py
python3 -B -m unittest test_pdf
python3 -B check_pdf.py
~~~

* [one_shift/check.py](one_shift/check.py) evaluates the Appendix A recurrence for the three computational entries of Table 3. It reads the sampler, profile parameters and target exponents from Lean source. It checks the bounds with exact arithmetic and Arb intervals. The DLWE gap remains a hypothesis.
* [bounds.py](bounds.py) checks the statistical bounds and the **earlier** frequency calculation. It compares all 54 full and compact losses at table precision, the checked-in CSV, selected Lean literals, and the TeX equations, budgets and tables. The [independent rational calculation](../Tests/classical_crosscheck.py) brackets the 18 classical entries. [numerics.txt](numerics.txt) records the output of `bounds.py --check --tex` and `FailureBounds.py`. The latter uses a C compiler and GMP unless run with `--python`.
* [check_pdf.py](check_pdf.py) checks the rendered coefficients, header and row labels, entries and dashes in Tables 1, 3 and 4. Table 2 quotes external estimates. These checks do not validate the prose or establish that the external inputs satisfy Lean propositions. [Source](test_bounds.py) and [PDF](test_pdf.py) tests intentionally alter selected claims to check that mismatches are rejected.

## Replaying Lean

For a smaller review, run `sh check-arithmetic.sh --cache`. It prints the definition of a classical cell, a sample 976 theorem, the quantum coefficients, the expanded expression and the statement of `quantum_compact`. It replays these four [arithmetic modules](check-arithmetic.sh) with their Mathlib imports. In particular, inspect the `full` hypothesis before applying the compact quantum inequality. This command skips the game proofs and numerical programs. Omit `--cache` if the imports are already built.

Use Lean and Mathlib 4.36.0 and Git. Run the check from `Lean/MultiTarget` in a checkout that includes the sibling Lean packages. Lake needs local copies of the pinned dependencies or network access to fetch them. Set `CHECK_JOBS=1` to reduce the number of concurrent verification processes.

```sh
sh check.sh
```

For the [CPA resource proofs](resources/README.md) alone, use `sh check.sh --resources`. This selects the [resource modules](resources/modules.txt) and their local import closure. Run `python3 -B resources/count.py --all` for all Table 4 cases without Lean.

The full [check.sh](check.sh) builds the imports in [dependencies.txt](dependencies.txt). In the resulting Lake environment, [verify.py](verify.py) compiles both [the release modules](modules.txt) and [the resource modules](resources/modules.txt) in a temporary directory, runs [Audit.lean](Audit.lean) and [ResourcesAudit.lean](ResourcesAudit.lean) and replays the batch in the Lean kernel. The replay covers the release modules. Lake builds the external imports separately. The release run used local source archives at the pinned dependency revisions and cached Mathlib objects. The repository uses the pinned Git manifest in [FrodoSecurity](../FrodoSecurity/lake-manifest.json).

[verification.txt](verification.txt) is the historical transcript for the original 109-module release at `45931d9`. The current sources also include the public 640 corollaries, the classical uniform-matrix proof, and the classical cell certificates. The [release policies](../Tests/claims/) check the selected statement shapes and choice sites before replay. Replay checks transitive axiom dependencies of **all** safe release declarations, not just the printed reports. `check.sh` also checks both comparison tables.

## Building the paper

Run pdfLaTeX until cross-references and bookmarks stabilize. Use a TeX Live installation with Latin Modern, TikZ and St Mary Road symbols. Run `python3 -B check_pdf.py` after rebuilding.

```sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error FrodoKEM-CCA-CPA-theorems.tex || exit 1
done
```
