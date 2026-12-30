# What the FrodoKEM proofs cover

Start with the [multi-target paper](MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf), the [byte-level model](FactoredFrodo/README.md) or the [claim index for the published FrodoKEM paper](FrodoSecurity/SECURITY-CLAIMS.md). They answer different questions. The first gives conditional security reductions. The second establishes functional results for an extracted program. The third tracks theorems from the published specification paper, including changes in the formal statements.

Two checks can be run independently from the repository root. See [dependencies and focused commands](BUILD.md).

~~~sh
sh Lean/check-evidence.sh
sh Lean/check.sh --cache
~~~

The first runs native tests, numerical checks and comparisons with the published tables. It reports differences between the checkout and the proof snapshot. The second builds and audits Lean declarations and also runs the numerical checks. A successful run leaves the model choices, numerical premises and adequacy of the reduction's resources open to review.

To inspect one part of the argument in isolation, run `sh Lean/MultiTarget/check-arithmetic.sh --cache`. It prints the definitions behind a classical cell and the compact quantum inequality, then replays the four arithmetic modules. Look for the `full` hypothesis of `quantum_compact`. Applying the theorem requires the expanded bound for the same algorithm.

## What would make the bound useful?

[Table 4](MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf) gives the exponent $x$ of an upper bound $2^{-x}$ on **one term**. With twice the absolute win bias as advantage, a row gives

$$
\operatorname{Adv}^{\mathrm{CCA}}_{\mathrm{KEM}}(A)
\le \lambda\,\operatorname{Adv}^{\mathrm{CPA}}_{\mathrm{PKE}}(B)+2^{-x}.
$$

The right side must be below one to say anything beyond the range of advantage. For example, find the FrodoKEM-976 rows for $2^{32}$ users and $2^{64}$ challenges each in the [CSV](MultiTarget/FrodoKEM-bounds.csv). The quantum DLWE column uses the following two bounds.

| Test | CPA term | Additive term | Monitor applications |
| --- | ---: | ---: | ---: |
| One pass | $2^{67}\operatorname{Adv}^{\mathrm{CPA}}(B_1)$ | $2^{-54.99}$ | 1 |
| Amplified | $4\operatorname{Adv}^{\mathrm{CPA}}(B_L)$ | $2^{-52.58}$ | Up to 24,296,003,999 |

Even a CPA upper bound of $2^{-67}$ for $B_1$ would leave the first right side above one. Using the other row requires a bound for $B_L$. See [`EqualLimits.row`](MultiTarget/lean/EqualRows.lean) for the minimum of the two expressions and [`publicCCA_oneShift_bits`](MultiTarget/lean/ShiftComparison.lean) for the conditional game statement.

Both tests obtain $2^{96}$ classical left-or-right ciphertexts. In the dense reference model they have the whole shared expansion table $T$ as input. Fixing $T$ makes a coherent lookup a known unitary in the model. The [resource proofs](MultiTarget/resources/README.md) bound the work and peak storage of the same CPA tests using explicit operation prices. In this example the literal expansion table alone uses $500{,}736\cdot 2^{384}$ bits. The one-pass test visits $2^{67}$ probes and compares at most $2^{164}$ candidates before cleanup. Amplification multiplies these two counts by at most $24{,}296{,}003{,}999$.

The [shared-oracle model](MultiTarget/resources/Shared.md) charges queries to one external $T$. The [classical cache](MultiTarget/resources/Lazy.md) samples private rows on demand. The [quantum seed database](MultiTarget/resources/Sparse.md) uses at most $2(Q+q_D)$ occupied cells per monitor pass. The [indexed test](MultiTarget/resources/Indexed.md) preserves the [classical scan](MultiTarget/resources/LazyLocal.lean) distribution, including ties. The [joint theorem](MultiTarget/resources/IndexJoint.lean) bounds its time and space and retains the lazy test’s weighted premise. The [quantum compiler](MultiTarget/resources/MonitorCost.lean) derives the monitor from local programs for the source and its probes. The [abstract bounds](MultiTarget/resources/Polynomial.md) take primitive prices as inputs. The [uniform circuit theorem](MultiTarget/resources/Uniform.md) derives prices for a fixed alphabet and charges generation. It applies to a measured adversary paired with a reversible implementation of its monitor. The [adaptive compiler](MultiTarget/resources/Adaptive.md) translates the whole source to the reference controller. Lean also checks parsed cursor and scalar gates, reversible encryption, and the coherent sparse scan. A [shared register layout](MultiTarget/resources/Physical.md) supports the full source. The physical compiler produces a matching schedule for a fragment with bounded challenge requests. A three-instruction source rules out one schedule for arbitrary hidden setups. For a fixed generator, connecting the remaining adaptive operations to the layout is open. These results give no practical budget for the example above.

To use an implementation budget, justify the primitive prices, advice, memory layout and coherent access to the tables. The [dense circuit estimate](MultiTarget/resources/Dense.md) is a separate paper argument with exact-real nonuniform advice. A single-user CPA estimate would also need a separate reduction to this multi-user game.

For FrodoKEM-640 at the same budgets the additive term alone exceeds one. [`joint640`](MultiTarget/lean/EqualJoint.lean) proves $512\le\mathrm{publicLoss}$ even with nonnegative CPA terms set to zero. This is a lower bound on a **loss expression**. It gives no lower bound on an adversary's success.

## Trace a claim back to its assumptions

| Claim | Where to inspect it | What needs separate justification |
| --- | --- | --- |
| Standard salted FrodoKEM, implicit rejection | [Profile](FrodoSecurity/SecurityProofs/Figure5/Profile.lean), [games](FrodoSecurity/SecurityProofs/Shared/Games.lean), [quantum source](MultiTarget/lean/PublicSource.lean) | One hidden bit across users, per-user challenge cap, shared expansion and ideal transform oracles. Challenges and decapsulation requests remain classical. The result does not cover eFrodoKEM or substitute concrete primitives for the ideal oracles. |
| Classical Eq. (5) | [`testAt`](FrodoSecurity/SecurityProofs/Figure5/ResidualCPA.lean), [`cca_shared_weighted`](FrodoSecurity/SecurityProofs/Figure5/WeightCCA.lean), [`cca_joint_compact`](MultiTarget/lean/ClassicalCompact.lean) | The test checks repeats among challenge derivation inputs and overlaps with public $G_2$ queries in either order. $F$ queries incur a separate charge. The compact theorem takes a bound on the expected weighted visits. [Normalization and the zero-query case](MultiTarget/PublicOracles.md#classical-bound) explain the selector. |
| Quantum Eq. (6) | [Original joint bounds](MultiTarget/lean/PublicJoint.lean), [one-pass game comparisons](MultiTarget/lean/OnePassGames.lean), [compact one-pass theorem](MultiTarget/lean/OnePassJoint.lean) | `publicCCA_onePass32` proves the one-pass row for $t\ge 2^{26}$ and $N\le t^2$. `publicCCA_onePass` covers both budget ranges and the correction for $N>t^2$. The [numerical game corollaries](MultiTarget/lean/EqualJoint.lean) use the original full bounds directly. |
| Oracle simulation | [Indexed classical](MultiTarget/resources/IndexJoint.lean), [scan](MultiTarget/resources/LazyJoint.lean), [quantum](MultiTarget/resources/MonitorCost.lean), [polynomial bounds](MultiTarget/resources/MonitorPoly.lean) | Check the classical distributional premise, the component obligations in `Parts` and the uniform cost bounds. |
| Physical monitor | [Generated schedule](MultiTarget/resources/PhysMonitor.lean), [game bound](MultiTarget/resources/PhysGame.lean), [counterexample](MultiTarget/resources/PhysWitnessFinal.lean) | Check the [supported language](MultiTarget/resources/Physical.md) and the fixed, potentially exponential control table. |
| Adaptive quantum controller | [Generated game](MultiTarget/resources/QGame.lean), [arithmetic](MultiTarget/resources/QCost.lean), [extraction](MultiTarget/resources/QSelectionGate.lean) | The game uses the reference readout. Arithmetic prices exclude the internals of AES and SHAKE. |
| Uniform quantum circuits | [Family theorem](MultiTarget/resources/UniformExecution.lean), [generated games](MultiTarget/resources/UniformGame.lean), [local checks](MultiTarget/resources/UniformBridge.lean) | Fix the Frodo profile. Check both generators, the basis equations and the assumed bound on the selector. The shared expansion XOR is an external operation. |
| Dense CPA resources | [Classical](MultiTarget/resources/ClassicalGame.lean), [quantum](MultiTarget/resources/QuantumJoint.lean), [counts](MultiTarget/resources/Counts.lean) | Erasing counters recovers the original tests. Time prices, scratch, source code and advice must cover the chosen implementation. The selector has a separate budget. |
| Statistical failure column | [Shared-table maximum](MultiTarget/lean/PublicWorst.lean), [integer calculations](GHS25/Correctness/correctness.py) | The worst-user calculation permits knowledge of all keys. It needs numerical upper bounds but no DLWE hypothesis. It leaves the CPA term intact. |
| Computational failure column for $2^{32}$ users | [One-shift test](MultiTarget/lean/ShiftColumn.lean), [finite inputs](MultiTarget/lean/ShiftCertificate.lean), [numerical procedure](MultiTarget/one_shift/README.md) | The matrix oracle is ideal. The induced one-column test has an **assumed** absolute advantage at most $2^{-33}$. A bound for the earlier frequency test cannot replace it. Table 2 supplies no such premise. Lean proves recurrence soundness. External programs evaluate the finite bounds. |
| Byte-level equivalence | [Draft-03 model](FactoredFrodo/IetfFrodoKEM.lean), [caller refinement](FactoredFrodo/CRefIetfRefinement.lean), [source and ABI](FactoredFrodo/CRef_to_Lean/SOURCE.md) | Review the draft transcription, extractor, native helper semantics, successful entropy draws and ABI assumptions. No compiler, production RNG, constant-time or hardware claim follows. |

Two other packages use different games. [GHS25](GHS25/README.md) studies a generic transform with a different key derivation. Its summary rounds exponents to the nearest hundredth and uses absolute win bias, capped at $1/2$. MultiTarget rounds exponents down and uses twice that bias. [ExplicitRejection](ExplicitRejection/README.md) proves an advantage and resource bound for the same passive KEM adversary in a single-challenge model. Its [primitive prices](ExplicitRejection/FO/Prices.lean) are hypotheses specific to that model.

## What can the checks detect?

* **Source identity.** At [`c26753e`](https://github.com/ilyamironov/FrodoKEM/tree/c26753ef09ba63b00f37a4351ea18174f55ab891), 19 C or header files and two Makefiles differ at the 48 snapshot paths. Run `python3 Lean/FactoredFrodo/CRef_to_Lean/check-source.py --require-match` to require equality. It should fail on this checkout. The ordinary snapshot check compares the reconstructed trees with both manifests. [The native comparison](FactoredFrodo/CRef_to_Lean/SOURCE.md#run-the-compiled-scalar-c-against-test-vectors) runs both scalar builds on twelve count-0 cases with the same entropy tapes. Agreement on these cases cannot establish equality for all inputs.
* **Publication drift.** [MultiTarget](MultiTarget/test_bounds.py) checks selected TeX formulas, Lean source literals, query budgets, all 54 entries and the CSV. [Rendered table tests](MultiTarget/test_pdf.py) introduce wrong values, reordered rows and changed labels in memory. [GHS25](GHS25/test_example.py) has its own checks for 99 entries. Recomputing a table does not validate its input hypotheses, the surrounding prose or the completeness of the model.
* **Proof drift.** The [release policies](Tests/claims/) check selected statements for dependencies on the named constructions. [Negative fixtures](Tests/replay_regression.py) exercise concealed witnesses, unreviewed choices, extra axioms and missing module data. [Kernel replay](LEAN-AUDIT.md) checks proof terms. The policies cannot decide whether a model captures every requirement in the original paper or standard.

This guide applies the review questions raised by [Symbolic Software](https://symbolic.software/blog/2026-12-23-anthropic-crypto-dump/) to this repository. That article reviewed a different project.
