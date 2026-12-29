# Lean verification and code review

[Build instructions](BUILD.md) · [FrodoKEM claims](FrodoSecurity/SECURITY-CLAIMS.md) · [GHS25 comparison](GHS25/README.md) · [Selection assumptions](GHS25/SELECTOR.md)

The [review guide](VERIFICATION.md) covers the current loss comparison, numerical premises and C snapshot scope. Historical counts below refer to the revisions indicated.

## Response to the December 2026 audit

The audit examined commit `b4a1be3`. This revision also applies the statement checks to the subsequent classical Figure 5 and FrodoKEM-640 results. The numbers in the audit describe the earlier tree.

### 1. What the classical bounds now compare

A query limit leaves local computation unrestricted. An existentially quantified CPA tester could ignore the CCA adversary and use unlimited computation. A proof that happens to construct a good tester does not constrain the witness available to a reader of its statement.

The revised reductions name the construction **in the theorem type**. Some conclusions still quantify over a proof of legality or a Boolean choosing between two specified tests. Neither lets the caller substitute an arbitrary attack.

| Family | How to identify the reduction |
|---|---|
| [Lemma 2](FrodoSecurity/SecurityProofs/AppendixC/Lemma2PaperBound.lean), [Lemma 4](FrodoSecurity/SecurityProofs/AppendixC/Lemma4PaperBound.lean) and [tight Eq. (3)](FrodoSecurity/SecurityProofs/AppendixC/Theorem1TightEq3.lean) | When the square of the slot count is at most the number of salts, the same-law result applies `winTest` and `hitTest` to `tightSolver`. Their advantages enter as a sum. The Frodo versions apply `baseTestToAdaptive` to each. |
| [GHS25 Theorem 7](FrodoSecurity/SecurityProofs/GHS/Theorem7.lean) and [Theorem 8](FrodoSecurity/SecurityProofs/GHS/Printed.lean) | `rowTest` fixes the two choices. `printed` specifies `printedSolver` using the least decapsulation cap. `printed_with_budget` takes a supplied cap and proves the joint hash and plaintext-check limit. |
| [GHS25 selection](FrodoSecurity/Selector/ClassicalCounted.lean) and [explicit rejection](FrodoSecurity/Selector/ExplicitCCA.lean) | The statements name the public tests. The counted classical result fixes the table average with `averagedRule`. |
| [Figure 5](FrodoSecurity/SecurityProofs/Figure5/ResidualCCA.lean) and [FrodoKEM-640](FrodoSecurity/Selector/ColumnCCA.lean) | `eventTest` and `Figure5Matching.selectorTest` are determined by the CCA adversary and public simulation. The statistical and column bounds use the same multi-target test. |

In Theorem 8 the prescribed solver can still be expensive. At the half-space cutoff it uses a fixed list alone. Below it the solver mixes list guessing with extraction. The [direct result](GHS25/README.md) avoids this list. No general local-time guarantee follows from the corrected statements.

**Migration.** Replace `Lemma2.exists_paper_bound_salted` and `exists_paper_bound_unrestricted` with `paper_bound_salted` and `paper_bound_unrestricted`. Use `Lemma4.multiuser_owPCA` and `GHS.Theorem7.public_witness` in place of `exists_multiuser_owPCA` and `public_reduction` in those namespaces. Callers that previously unpacked an arbitrary solver should unfold the named test and use the remaining legality proof or branch index.

### 2–5. Changes to the games and the paper exports

- **Noise change.** The same-law tagged comparison remains under `Paper.Theorem1`. The tagged construction uses the public key in the final hash only. The two-law statements are under `Paper.Theorem1.Conditional`. The common-kernel representations remain hypotheses. The matrix applications under `Realization` require a finite-coin realization that has no instance here.
- **Quantum count bound.** [CountThreshold](FrodoSecurity/SecurityProofs/Quantum/Figure5/CountThreshold.lean) proves that the full extended bound exceeds one at $2^{30}$ combined hash calls for level 640. It covers all three levels and the sum over slots. This diagnoses the loss in the reduction. Improving it remains open.
- **Oracle access.** The main quantum CCA results expose Gen and both tagged expansion streams. The two controllers with hidden expansion now appear under `Paper.Theorem2.Restricted`. Their adversaries cannot run general public encryption with that table. The internal `one_tester` result now selects an index in the specified family of slot tests, including a constant test for the empty case.
- **LEAK binding.** [The corrected games](FrodoSecurity/SecurityProofs/Additional/RobustnessBinding.lean) generate one honest pair for K,PK–CT. For K–CT the adversary may choose either of two pairs for each ciphertext, including the same pair twice. Both results follow from the malicious-key bound with no additional final-hash queries.

### 6–7. Additional results and limits

- **Honest failure.** [`honest_mismatch_lt`](FrodoSecurity/SecurityProofs/Correctness/HonestExpansion.lean) proves the Table 4 upper bounds on honest shared-secret mismatch at the IETF byte interface for all twelve profiles. The encryption seed may depend on the public key. Conditioning on the key row leaves the selected encryption row fresh because it has a different domain tag. The expansion table is uniform and independent of the joint law of the tapes and remaining primitives. The conclusion does not cover a fixed SHAKE expansion.
- **Robustness and binding.** [HonestCollision](FrodoSecurity/SecurityProofs/Additional/HonestCollision.lean) proves an average collision bound of $2^{-127}$ for a uniform shared 128-bit matrix-seed map. SCFR requires distinct public keys. Some MAL games take the public and secret keys separately. The proofs charge the MAL witnesses at most 0, 2 and 0 public hash queries for CT–PK, CT–K and K–PK respectively. The last case assumes `hdiff`.
- **Quantum CPA and DGS.** `Paper.Theorem2.Programmed` omits the repeated-input comparison. `UniformMonitor` studies a separate uniform-design experiment. [Theorem 5](FrodoSecurity/SecurityProofs/Lattice/Theorem5EndToEnd.lean) supplies a variable-width decoder. [Remark 3](FrodoSecurity/SecurityProofs/Lattice/Remark3DGS.lean) supplies a generic adaptive replacement bound of $8N\varepsilon$ for $N$ queries. This loss can exceed one. The duplicate export suggesting a composition has been removed.
- **Shared expansion.** The [GHS25 selector notes](GHS25/SELECTOR.md) distinguish the classical bounded-program result from the assumed reporting laws and the uninstantiated quantum monitor. The [numerical tables](GHS25/README.md) are Python evaluations. The [separate 640 certificates](GHS25/Correctness/README.md) establish the specific inequalities used in the Figure 5 corollaries. No seeded-column hardness estimate is inferred.
- **Cost and primitive models.** The [claim index](FrodoSecurity/SECURITY-CLAIMS.md#classical-models-and-costs) records the decoded oracle interface, independent hashes and the gap between component costs and the exported distinguishers. The final clause of [the matrix cost certificate](FrodoSecurity/SecurityProofs/Shared/ReductionComplexity.lean) now equates the simulator’s multiply-add count on every input to the stated budget. The normal-form intermediate results are exported. The old all-row noise switch is excluded from the numerical guidance. The [one-bit example](FrodoSecurity/SecurityProofs/Quantum/FinalQueryBudget.lean) now includes an explicit QROM observation.
- **C boundary and test vectors.** The C connection relies on the parser frontend, hand-written pack, multiplication and encoding summaries, ABI assumptions and prior native solver evidence. See [SOURCE.md](FactoredFrodo/CRef_to_Lean/SOURCE.md). The ordinary checks do not rerun those historical solvers. The [official vector test](FactoredFrodo/Tests/KatCheck.lean) checks the seed and uses fixed DRBG tapes for FrodoKEM-640-SHAKE, count 0. It compares the entire public key, secret key, ciphertext and both shared secrets against the repository response. It does not verify the DRBG.

## Release checks added after `45931d9`

The [release policies](Tests/claims/) name the public reductions, their required result constants and the reviewed uses of choice. The [statement checker](Tests/ReleaseStatements.lean) inspects theorem types and definitions behind them. It rejects missing claims, unrestricted witnesses hidden behind definitions or logical wrappers, and changes to the set of reviewed declaration/operator pairs. The existence of a legality proof does not hide the CPA test. ExplicitRejection checks the named compilers, not only the weaker existential corollaries.

[Kernel replay](GHS25/Replay.lean) rejects project axioms and follows transitive dependencies of safe declarations, including opaque bodies and additional proof copies. The [regression suite](Tests/replay_regression.py) compiles clean and negative examples before testing the expected audit decisions. A compilation failure cannot stand in for an audit rejection.

Review a changed policy in the same environment and with the same module list as its replay: `lean --run Tests/ReleaseStatements.lean --list-choices modules.txt Tests/claims/multitarget.txt` from `Lean/` with the generated files on `LEAN_PATH`. Listing is not verification. Review a new choice at its source before adding a `review` line. A changed use inside an already reviewed declaration still needs code review. The checks cannot infer the intended game, test cost, or hardness assumptions.

## Reproducible checks

The core library inventory covers 1,460 library modules and eight Lean test files: 1,272 ordinary modules, 187 selector modules and the selector entry point. The standard check also runs the [multi-target](MultiTarget/README.md#replaying-lean) and [explicit-rejection](ExplicitRejection/README.md#verification) replays in their own environments. The audit figures below record the earlier 1,412-module revision. The [optional VCVio experiment](Extras/VCVio-1a771a60) is outside this inventory.

[StatementAudit](FrodoSecurity/Tests/StatementAudit.lean) walks declaration types and values directly, independently of the cached axiom sets. It fails on a reachable axiom other than `propext`, `Classical.choice` or `Quot.sound`. It inspects 60 named conclusions for unrestricted existential witnesses and checks eleven explicit references to reduction algorithms. The syntactic checks complement review of the definitions. They cannot establish efficiency or rule out every vacuous statement.

| Lean 4.36.0 check | Coverage at the time of the audit |
|---|---|
| [Security claims](FrodoSecurity/FrodoSecurityClaims.lean) | 12,576 theorems in the imported security namespace |
| [Ordinary declarations](FrodoSecurity/Tests/AuditAllDeclarations.lean) | 37,074 declarations in 1,263 modules |
| [GHS25](FrodoSecurity/SecurityProofs/Claims/GHS.lean) | 5,041 declarations, including 2,972 theorems and 124 required names |
| [GHS25 with FrodoPKE](FrodoSecurity/SecurityProofs/GHSFrodo/Audit.lean) | 575 declarations, including 390 theorems, plus 3,130 supporting declarations |
| [Selection](FrodoSecurity/Selector.lean) | 2,753 declarations including 1,689 theorems in 148 modules |
| Independent axiom traversal | 39,329 safe declarations including 23,106 theorems. Only the three standard axioms above were reachable. |

These inventories overlap. The independent traversal selects declarations by their module in the imported environment. Kernel replay reads the serialized modules directly, including declarations shared with dependencies. Their totals can differ.

The [kernel replay](GHS25/Replay.lean) reads the serialized declarations and checks their proof terms with Lean's kernel. It reports declarations shared with imports and checks additional proof terms for the same name under fresh names. Replay excludes unsafe or partial declarations and fails if any excluded declaration is a theorem.

## Redundancy and unused code

The [dependency exporter](FrodoSecurity/Tests/DeclarationDependencies.lean) covers all three packages, including the selector library. It recorded 39,817 declarations and 368,066 references between local declarations. All references resolved. Fourteen modules contain only imports or checks.

The [review script](FrodoSecurity/Tests/review_dependencies.py) checks both inventories against the source files and checks the selector replay list against the explicit imports. It looks for private definitions and theorems with neither an elaborated caller nor a source reference outside their declaration. The final scan returned no such candidates. This conservative check cannot establish that every declaration is needed. Typeclass inference, simplification, generated declarations and downstream users can all affect reachability.

The earlier cleanup removed 13 unused private lemmas and two redundant private instances. The [Figure 5 budget proof](FrodoSecurity/SecurityProofs/Figure5/OneChallengeFormBudget.lean) now uses the surviving imports. The cleanup also consolidated the following proofs.

- [Auxiliary random oracles](FrodoSecurity/SecurityProofs/AppendixC/STBaseINDCache.lean) use one cache simulation. The message–salt result specializes the arbitrary-address result. The old GHS25 import path still works.
- [Quantum union bounds](FrodoSecurity/SecurityProofs/Quantum/Union.lean) use the same scalar estimate for the circuit and the three measured-tree arguments.
- [Reversible query plans](FrodoSecurity/SecurityProofs/GHSFrodo/QueryPlan.lean) supply the [selector](FrodoSecurity/Selector/Multiplex.lean) with the gate calculus and its realization proof. `Multiplex.Calls` and `Multiplex.Reversible` are now abbreviations. Constructors and common eliminators are re-exported. Metaprograms that refer to generated declarations by exact name should use `Frodo.Security.GHSFrodo.Reprogram`.
- [Probability laws](FrodoSecurity/SecurityProofs/Shared/PMFLaws.lean), classical selection averages and [shifted column estimates](FrodoSecurity/Selector/Column.lean) are shared across proofs. The [one-key result](FrodoSecurity/Selector/PublicFailure.lean) supplies a filter mass bound to the same estimate as the multi-user proof.

The C model and IETF specification retain independent byte-codec proofs. Their [import check](FactoredFrodo/Tests/imports.py) enforces the separation. The [lattice](FrodoSecurity/Tests/LatticeBlockCompatibility.lean) and [model](FrodoSecurity/Tests/ModelCompatibility.lean) tests check the shared interfaces. Public theorem entry points, vendored sources and [native evidence](FactoredFrodo/CRef_to_Lean/native-evidence/README.md) remain available even when no other library module refers to them.

## Reproduce the dependency review

After building, run from `Lean/FrodoSecurity`. The complete [check script](check.sh) runs these steps automatically.

~~~sh
tmp=$(mktemp -d)
export FRODO_AUDIT_DEPS_OUT="$tmp/dependencies.tsv"
lake env lean Tests/DeclarationDependencies.lean
python3 -B Tests/review_dependencies.py "$FRODO_AUDIT_DEPS_OUT" --modules-out "$tmp/modules.txt"
lake env lean --run ../GHS25/Replay.lean "$tmp/modules.txt"
~~~

Inspect every candidate in context before removing it. The review also compared the graph with unused simplifier arguments, then rechecked the affected files and their public declarations.
