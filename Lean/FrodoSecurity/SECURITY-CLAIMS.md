# FrodoKEM security claims

The [annotated published paper](../FrodoKEM-annotated-claims.pdf) is the statement-by-statement guide. Each highlighted statement links to a concise note with its status, any change in the checked statement, and the Lean declarations. The original paper text and links are unchanged. [Notes source and rebuild instructions](../VerificationNotes/README.md). The notes open with the [Theorems 1 and 2 matrix](../FrodoKEM-annotated-claims.pdf#page=56), organized by scheme, users, and targets.

The [multi-target proof guide](../MultiTarget/README.md) covers the separate CCA-to-CPA reductions with public noise expansion and the conditional bound for public-key selection.

## Lean entry points

The [paper exports](FrodoPaperTheorems.lean) are under `Frodo.Security.Paper`. Other names below are relative to `Frodo.Security`. The [audit response](../LEAN-AUDIT.md) identifies changes to the statements and the remaining hypotheses.

| Printed location | Checked result | Scope |
|---|---|---|
| §§4–5, Tables 1–5 | `Decoding.lemma1`, `PKECorrectness.noise_cancellation`, `WorstMessage.multi_user`, `FailureBounds.every_profile_strict` and [`HonestKEM.honest_mismatch_lt`](SecurityProofs/Correctness/HonestExpansion.lean) | Honest byte-level shared-secret mismatch is below $2^{-138.7}$, $2^{-199.6}$ and $2^{-252.5}$ respectively at levels 640, 976 and 1344 under ideal expansion. The remaining inputs are independent of the table. The proof covers all twelve profiles. |
| §7.1.1, Theorem 1, Figure 5 | `Theorem1.one`, `many` and their finite-coin variants. The normal-form steps are `mixed_le_normal` and `normal_le_uniform`. | Classical adaptive CCA to LWE. The multi-target proof sums over challenge slots. The [separate joint reduction](#classical-figure-5-rejection) uses a single specified multi-target CPA test. |
| §7.1.1, tagged final hash | `Theorem1.tight_eq3_same_law` | If the square of the number of challenge slots is at most the salt-space size, the bound uses the sum of two CPA advantages. Both tests run the same recovery solver. The coins use $G(m,\mathrm{salt})$ and the final hash includes the public key. Full GHS25 also tags the coins. |
| §7.1.2, Theorem 2 | `Theorem2.one_to_lwe`, `multi_ext_to_lwe`, `multi_ext_to_lwe_sum` | Coherent access to Gen, both expansion tags and the transform hashes. Decapsulation is measured. See [the limits below](#quantum-queries). |
| Appendix C.1, Lemmas 2–4 | `Lemma2.owPCA_le`, `paper_bound_salted`, `paper_bound_unrestricted`, `Lemma4.multiuser_owPCA` and `Lemma4Tight.tight_multiuser_owPCA` | Plaintext checks count. The latter two results cover untagged Figure 8 and tagged $U$ respectively. `Renyi.lemma3` and `NoiseTape.experiment_substitution` apply to the draws represented in their experiments. |
| Appendix C.1.4 | `Theorem3.ordinary_bound`, `adaptive_matrix_bound`, `adaptive_frodo_uniform_secret`, `Theorem4.counted_theorem4` and `circuit_theorem4` | The normalized single-challenge hybrid pays 16 column and 16 row gaps. The multi-user single-secret bound charges columns per user and rows per ciphertext. The pivot and circuit proofs have different sample and cost models. |
| Appendix C.1.5 | `Theorem5.full_radius`, `certified_bit_time_decoder`, `Remark3.remark3_adaptive_8eps` and `Remark4.radius_fraction` | The decoder uses variable-width discrete Gaussian sampling (DGS). Remark 3 bounds the replacement loss for a generic adaptive controller. Applying it to this decoder would require a controller instantiation and a useful bound on the accumulated error. |
| §7.3 | `Section73.frodoPKE_ano_cpa_*`, `saltedFO_ano_cca`, `scfr_cca_bound` and the binding results | LEAK permits reusing one key in the ciphertext-binding game and uses one key when the public key is fixed. SCFR requires distinct public keys. [`ideal_pkCollisionProb_bound`](SecurityProofs/Additional/HonestCollision.lean) bounds average honest key collisions by $2^{-127}$ with a uniform matrix-seed map. Some MAL games take separate public and secret keys. The MAL witnesses use at most 0, 2 and 0 public hash queries for CT–PK, CT–K and K–PK respectively. K–PK assumes `hdiff`. See [stronger games](../STRONGER-GAMES.md). |
| §8 | `Frodo.KEM.Profile.wire_sizes` and `CRefINDCCA.indCCA_eq` | Functional outputs of the scalar reference under ABI and entropy assumptions. SIMD, timing, faults and concrete-to-ideal substitutions are outside the result. |

### Classical models and costs

The Figure 5 classical LWE proofs expose decoded matrix and noise queries. They use three independent random oracles for $G_1,G_2,F$. The model omits raw SHAKE output and arbitrary forward or inverse AES queries. Domain separation in one concrete SHAKE implementation remains outside the proof. The exported tight slot argument uses $32n+64$ switched samples, where $n$ is the Frodo dimension. The older internal `Figure5ClassicalGen` bound switches simulator rows as well and can exceed one even at small budgets.

The tagged noise switch lives under `Theorem1.Conditional`. The hypotheses `hreprP` and `hreprQ` must identify both success probabilities with **one** function of independent draws under two laws. That identification and the draw count remain open for public expansion. The `Theorem1.Realization` exports separately require a `FrodoRealization`. No profile supplies one here. Uniform finite coins can represent only probabilities that are multiples of the reciprocal coin-space size.

The named tests specify probability experiments. Some sample complete ideal tables. Oracle caps alone give no bound on local computation. `Paper.Complexity` meters selected components, including a finite Gaussian sampler using 330-bit words, a matrix simulator and a circuit model. Those costs cannot be assigned directly to the IETF word sampler, the pivot reduction or the full CCA simulation. Computational applications need a time bound for the actual distinguishers.

### Quantum queries

Let $q$ count public $G_1,G_2,F$ calls together. The [count threshold](SecurityProofs/Quantum/Figure5/CountThreshold.lean) proves that the full single-user bound exceeds one whenever $q^2$ reaches $2^{59}$, $2^{91}$ or $2^{123}$ at levels 640, 976 and 1344, respectively. For FrodoKEM-640 this includes $q=2^{30}$ even at zero LWE advantage. These are sufficient thresholds for a trivial bound. They imply no attack. With $N$ challenge slots and $q_D$ decapsulations, `multi_sum_gt_one` uses the simulated count $q+3(N-1)+4q_D$.

- `Theorem2.Restricted` gives the adversary only $G_1,G_2,F$. The reduction can use the hidden expansion table. These statements do not model public encryption or failure search through that table.
- `Theorem2.Programmed.multi_parallel_cpa_salted_eq4` concerns a depth-sensitive CPA game with programmed slots. Repeated derivation inputs need a collision comparison to reach honest Figure 5. `Theorem2.UniformMonitor` uses uniform designs with a fixed dummy seed. Its LWE theorem is separate.
- For the tagged scheme, `QuantumTagged.CPA.theoremtwo_cpa` and `QuantumTagged.CPA.Matrix.theoremtwo_matrix` concern front-loaded CPA. `Tagged.Adaptive.game_gap_by_honestHit` still uses the secret decoder. The independent-coefficient spread exponents do not apply to fixed short-seed encryption.

The [adaptive Figure 5 CCA supplement](../DEPTH-SENSITIVE-CCA.md) now connects the measured source to a multi-target CPA test or two mixed seeded-design tests. It constructs the public batch monitor and proves the joint tape law. Its public quantum ports cover the three transform hashes. The full-oracle count threshold above still applies to the earlier reduction with extra coherent primitive access.

## Classical Figure 5 rejection

The result applies to **FrodoKEM with implicit rejection**. Let $u$ be the number of users, $c$ the challenge limit per user and $N=uc$. Let $g,f,d$ cap the adversary's public calls to $G_2$, public calls to $F$ and decapsulations, respectively. Let $M,S,K,D$ denote the numbers of possible messages, salts, prekeys and public-key digests. The fallback and prekey have the same format.

Write $C$ for a complete ciphertext, salt included. A challenge with prekey $k_i$ uses $F(C_i,k_i)$. A rejection for user $j$ uses $F(C,s_j)$, where $s_j$ is that user's fallback. These inputs coincide exactly when $C=C_i$ and $s_j=k_i$. Comparing all prekeys with all fallbacks would discard the first condition.

In the reference game the challenger returns independent session keys. A public $G_2$ query or successful decapsulation reads a prekey. A rejection uses only the encryption coins from $G_2$. Define $R$ as the probability that a later public $F$ query or acceptance uses a challenge's final input, or that a rejection does so after that challenge's prekey has been read. [The separate rejection lemma](SecurityProofs/Figure5/MatchingCCA.lean) bounds rejections on unread prekeys by $dL/K$, where

$$
L=1+\binom{N}{2}/S.
$$

At any one ciphertext, the number of matching challenges is at most one plus the number of pairs with equal salt. [The salt argument](SecurityProofs/Figure5/MatchingSalt.lean) accounts for future pairs even when challenges and decapsulations are interleaved.

### One CPA test bounds the residual and the full game

Use the FrodoKEM normalization $2|\Pr[\mathrm{win}]-1/2|$ for both advantages. Write $P$ for the advantage of **one multi-target FrodoPKE IND-CPA test**, with the same $u$ users, the same cap $c$ and one hidden bit for all challenges. Let $p_{\rm dup}$ be the probability of a repeated serialized public key. For fixed key pairs, maximize the decryption failure probability over users and messages, then average over keys to obtain $\delta$. Define $\alpha$ analogously by maximizing the probability of any single PKE ciphertext over users, messages and ciphertexts. Both inner probabilities use a uniform encryption seed.

The adversary determines the test. The [fixed-setup construction](SecurityProofs/Figure5/ResidualCCA.lean) is `eventTest`. The [public-selection construction](SecurityProofs/Figure5/WeightIdeal.lean) is `Figure5Matching.selectorTest`, which uses a common tape covering every setup in the experiment. The theorem fixes that construction before quantifying over a proof that the test is legal.

[The residual theorem](SecurityProofs/Figure5/ResidualCCA.lean) gives

$$
R \le P + L\left(\frac{f+d}{K}+\frac{g}{M}\right)
 + \frac{Ng+\binom N2}{MS}
 + \frac{\binom u2}{D}+p_{\rm dup}+g\delta+d\alpha .
$$

[The full CCA theorem](SecurityProofs/Figure5/ResidualShared.lean) bounds the normalized CCA advantage by the same right-hand side plus the cost of [overlaps at challenge issuance](SecurityProofs/Figure5/EarlierFinalGame.lean),

$$
\frac{N(g+d)+\binom N2}{MS}
+\frac{N(f+d)+\binom N2}{SK}.
$$

Each decapsulation uses at most one final input. Counting both branches together includes unread rejections in the $f+d$ budget. **Do not add $dL/K$ again.** The same bounds hold with a common random setup. Average the rates and the signed game probabilities over this setup before taking the absolute value of the distinguishing gap.

### Why the test works

1. **Separate guesses from reads.** [Until a prekey is read](SecurityProofs/Figure5/ResidualCount.lean), a final-hash input guesses one suffix for one ciphertext. For reads, track whether a challenge and a public query use the same derivation input, in either order.
2. **Simulate decapsulation using public queries.** With distinct honest digests, [accepting on an earlier challenge's derivation input](SecurityProofs/Figure5/ResidualBridge.lean) would reproduce that user's entire challenge ciphertext. The game refuses that query. The simulator re-encrypts from the public $G_2$ log and otherwise uses the fallback. [A mismatch](SecurityProofs/Figure5/ResidualDec.lean) requires an incorrect logged encryption or acceptance without a logged match. The former costs $g\delta$, the latter $d\alpha$.
3. **Change all challenge messages together.** [The CPA test](SecurityProofs/Figure5/ResidualCPA.lean) submits a fixed dummy and an independent random message, and monitors derivation inputs. On the [dummy branch](SecurityProofs/Figure5/ResidualDummy.lean) the random message remains hidden. A later guess must match the salt. Earlier queries and repeated challenge inputs are charged separately. This gives coefficient one on $P$ without guessing a challenge slot.

### Standard FrodoKEM-640

Take $u=2^{32}$, $c=2^{64}$ and $g=f=d=2^{64}$ as separate caps. Then $N=2^{96}$, $M=K=D=2^{128}$ and $S=2^{256}$. The [fixed-primitive bound](SecurityProofs/Figure5/ResidualProfile.lean) retains the collision probability of the public matrix seeds and both rates. For the numerical result, [sample a uniform function](SecurityProofs/Figure5/ResidualSetup.lean) from 16-byte master seeds to 16-byte matrix seeds independently of a shared ideal expansion table with distinct key and encryption tags. All users, the adversary and the CPA test share the setup. The three transform hashes $G_1,G_2,F$ are separate classical random oracles.

The duplicate-key charge is at most $\binom u2 2^{-127}$, allowing equal master seeds as well as equal hash outputs. The [ciphertext mass](SecurityProofs/Figure5/ResidualSpread.lean) is at most $2^{-256}+2^{-9600}$ on average. With $\delta$ also averaged over setup, [cca_ideal640](SecurityProofs/Figure5/ResidualIdeal.lean) proves

$$
\max\{ R,\mathrm{Adv}_{\rm CCA}\}
 < P + 9\cdot 2^{-65} + 2^{-126} + 2^{64}\delta .
$$

| Source of the failure estimate | Upper bound on $\delta$ | Additive bound above $P$, rounded outward |
|---|---:|---:|
| [Lean union bound](SecurityProofs/Figure5/ResidualFailure.lean) and [failure_cost640](SecurityProofs/Figure5/ResidualIdeal.lean) | $2^{-106.7}$ | $2^{-42.69}$ |
| [Separate integer certificate](../GHS25/Correctness/README.md) for the same FrodoPKE error statistic | $2^{-118.032}$ | $2^{-54.02}$ |

The first row uses $u$ times the single-user bound $2^{-138.7}$. The sharper estimate includes the finite encryption-table correction and requires no computational selection assumption. The displayed rounding and the sharper estimate are external to Lean. For a CCA win-bias comparison, divide the entire CCA inequality by two. $R$ itself is an event probability.

### Public-key selection for Figure 5

For the same users and query caps, [cca_ideal640_weighted](SecurityProofs/Figure5/WeightIdeal.lean) replaces the worst-user rate $\delta$ in the preceding inequality by a **selected rate**. It requires no hardness assumption for this change.

Fix the setup and key pairs. Let $p_i$ be user $i$'s maximum failure probability over messages for a uniform encryption seed. Choose one of the $g$ public $G_2$ slots uniformly. Let $s_i$ be the probability that the simulated query in this slot carries user $i$'s digest and a valid message and salt. Repeats count. An unused slot, an unmatched query or a collision among honest digests selects nobody. The collision charge is already in the bound.

The [simulation](SecurityProofs/Figure5/WeightVisits.lean) assigns the slot before returning its coins. It continues without learning whether decryption failed. Thus the choice can depend on earlier public responses and the shared table, while the secret key enters only through $p_i$. Averaging over setup and keys gives

$$
\delta_{\rm sel}=\mathbb E\!\left[\sum_i s_i p_i\right]
\le \mathbb E[\max_i p_i]=\delta .
$$

**How close is this to one user?** Write $\delta_*$ for the fresh-noise coefficient from the frequency estimate and $e_{\rm sel}$ for an upper bound on the absolute acceptance gaps of the induced one-column decisional learning with errors (DLWE) tests. These tests use the actual seeded matrix generator. Let $C_K,C_E$ denote the [shared-table corrections](../GHS25/SELECTOR.md#standard-frodokem-with-implicit-rejection). The [selector theorem](Selector/FigureSelection.lean) gives

$$
\delta_{\rm sel}\le (1+2u e_{\rm sel})\delta_*+C_K+C_E .
$$

When $e_{\rm sel}\le 1/(2u)$, the leading term is at most twice the fresh coefficient. That coefficient can be looser than the single-user bound. The union bound enters only in the small table corrections.

**The Frodo-640 noise distribution.** The [sampler theorem](Selector/CertSampler.lean) identifies the law of one coefficient with the output of the IETF sampler on a uniform 16-bit word, reduced modulo $2^{15}$. The [certificate](Selector/CertProof.lean) proves the following numerical bound for that law, without any hardness hypothesis.

$$
\delta_*+2^{-162}\le 2^{-138.352}.
$$

This coefficient bounds the fresh-noise contribution in the selection proof. It differs from both the single-user failure probability and the expected worst-user probability. The [proof of the coefficient](../GHS25/Correctness/README.md#lean-proof-for-frodo-640) uses the same sampler for both matrix generators.

Let $q_{\rm XOF}$ count the adversary's full-buffer expansion lookups across both tags. Use $q_{\rm XOF}\le N+3\cdot2^{64}$ and the caps above. The [two table corrections](Selector/CertPrice.lean) then satisfy $C_K+C_E\le 2^{-162}$. The next two bounds use the same public simulation.

**Without a selection hardness assumption.** A uniform embedded user is selected with probability at most $1/u$. Applying Cauchy–Schwarz to that selection and the failure estimate costs $\sqrt u=2^{16}$ in the low frequencies. The [second-moment certificate](Selector/StatProof.lean) gives
$$
\delta_{\rm sel}\le \tfrac{99}{100}\,2^{-113}+2^{-162}.
$$
After multiplication by $2^{64}$ and addition of the remaining charges, [cca_stat640](Selector/StatCCA.lean) gives
$$
\max\{R,\mathrm{Adv}_{\rm CCA}\}<P+2^{-49}.
$$
This is a bound on the selected rate in the proof. The separate estimate of the expected maximum over users above uses a different calculation.

**With one DLWE test.** Let $a$ be a uniform 16-byte public seed and $A=\operatorname{Gen}(a)$ for the fixed AES or SHAKE matrix generator. Let $s,x$ be independent columns with the IETF noise law and $y$ an independent uniform column. Write $e$ for the absolute acceptance gap of [one randomized test](Selector/ColumnSelection.lean) between $(a,A,As+x)$ and $(a,A,y)$. This is the existing [colAdv](SecurityProofs/Classical/Figure5/FreshMatrixHybrid.lean) game. The test [mixes the frequency contributions](../GHS25/SELECTOR.md#standard-frodokem-with-implicit-rejection) before the absolute value is taken.

For every value of $e$, [cca_column640](Selector/ColumnCCA.lean) proves that the **same multi-target CPA test** satisfies
$$
\max\{R,\mathrm{Adv}_{\rm CCA}\}
 < P+\min\left\{2^{-49},\
 9\cdot2^{-65}+2^{-126}+2^{-74.352}+2^{-41.352}e\right\}.
$$
The coefficient of $e$ comes from $2^{64}\cdot 2u\cdot2^{-138.352}$. If $e\le 2^{-32}$, [cca_column640_bits](Selector/ColumnCCA.lean) bounds the additive loss by $2^{-61.829}$. The [earlier theorem](Selector/CertCCA.lean) assumes gaps at most $2^{-33}$ for every plain and shifted test. That threshold also keeps the correctness charge alone below or equal to $2^{-73.352}$.

**Tighter duplicate-key bound.** [cca_column640_tight](Selector/DuplicateColumn.lean) replaces the coefficient 9 above by 7. The same seeded gap threshold now gives $2^{-62.19}$. The [Gaussian alternative](GAUSSIAN-SWITCH.md) takes a single uniform-matrix column per test and a programmable ideal matrix table. The checked conditional losses are $0.873\cdot 2^{-61}$ at $T\le 2^{128.8}$ and $0.938\cdot 2^{-61}$ at $T\le 2^{129}$ under the specified gap hypothesis.

**Scope.** Neither the oracle caps nor the sampler determine the computational hardness of the seeded column game. For each seed, at most $25^{1280}$ columns occur among $2^{9600}$ possibilities. An [unrestricted support test](Selector/ColumnSupport.lean) has gap at least $1-2^{-3200}$. This test need not be efficient and the lower bound does not apply to the specific selector test. Lean verifies probability laws and query counts. The reductions use finite random tables, existential lookup and real-valued sampling probabilities. Time-bounded estimates of $P$ or $e$ require implementations and cost bounds. The result is classical and retains the ideal oracles.

From `Lean/FrodoSecurity`, run `lake build Selector.ColumnCCA` for the combined result or `sh ../check.sh --selector-only` for the selector audit and kernel replay. The [worst-user certificate](../GHS25/Correctness/README.md) has its own Python checker.

## GHS25 in Lean

The [GHS25 guide](../GHS25/README.md) compares the [printed and verified bounds](../GHS25/GHS25.pdf) for the salted transform of Glabush, Hövelmanns and Stebila. The [generic reductions](SecurityProofs/Claims/GHS.lean) address Theorems 5–8. The [quantum FrodoPKE results](SecurityProofs/GHSFrodo/Frodo.lean) use explicit rejection, uniform public matrices and either fresh noise or shared ideal seed expansion. The original seeded bound takes a [one-pass query hypothesis](SecurityProofs/GHSFrodo/SeedMonitor.lean). These results leave the Figure 5 statements above unchanged.

The [classical reduction](../GHS25/SELECTOR.md) uses the [specified multi-target CPA test](Selector/ClassicalDirect.lean) `GHS.Theorem8.selectorTest` for implicit rejection with an explicit public-key collision charge. The [fresh sampler](Selector/ClassicalResult.lean) and [shared ideal table](Selector/ClassicalCounted.lean) results bound the selected user's error using one-column LWE tests. The shared case derives the selector from a [bounded classical program](Selector/ClassicalBudget.lean) with explicit tagged lookups. The [transfer](Selector/ClassicalTransfer.lean) charges linearly for access to key entries and uses the smaller of two empirical error bounds. Both retain the multi-target PKE term.

For **classical explicit rejection**, [to_passive and to_indCPA](Selector/ExplicitCCA.lean) compare the adaptive multi-user game with a simulation making zero external decapsulations, then reduce to one multi-target PKE test. The [fresh-word application](Selector/ExplicitFrodo.lean) prices the public log and the passive overlap test separately. The [query bounds](Selector/ExplicitCompiler.lean) allow one additional final hash per decapsulation. See [the assumptions](../GHS25/SELECTOR.md#classical-explicit-rejection).

The [multi-user reduction](SecurityProofs/GHSFrodo/MultiUser.lean) accepts a bound on the expected maximum failure probability. The [public selector](Selector/Source.lean) bounds the rate of the user identified by a measured query, using additional one-column LWE tests. For counted circuits, an adversarial expansion budget $q_{\rm XOF}$ gives at most $q_{\rm XOF}$ key-tag calls in the selector and $2(q_{\rm XOF}+2q_G)$ total expansion calls per complete monitor pass, counting both traversals. The [implementation conditions](../GHS25/SELECTOR.md) require the measured distributions and monitor readout to match the game. No instance constructs the full quantum monitor here. The classical seeded version also takes a reporting hypothesis. The counted classical version derives the reporting guarantee for the stipulated bounded program.

## Verification

The [scalar C refinement](../FactoredFrodo/CRef_to_Lean/SOURCE.md) trusts the pycparser frontend and hand-written summaries of packing, multiplication and encoding. The standard checks reuse earlier native solver evidence. They include a [byte-for-byte check](../FactoredFrodo/Tests/KatCheck.lean) of the official FrodoKEM-640-SHAKE vector at count 0.

The [claims build](FrodoSecurityClaims.lean) checks transitive axioms of security theorems. The [library-wide audit](Tests/AuditAllDeclarations.lean) checks private and generated declarations as well. The [statement audit](Tests/StatementAudit.lean) also traverses proof dependencies directly and checks the form of the reductions. See [audit coverage](../LEAN-AUDIT.md) and [build and replay instructions](../BUILD.md).
