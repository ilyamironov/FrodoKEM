# Adaptive quantum CCA for standard FrodoKEM

The new [joint reduction](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgressCPA.lean) covers the Figure 5 measured game with implicit rejection, fixed matrix generation and shared ideal noise expansion. The public ports for $G_1,G_2,F$ accept coherent queries. Issuance and decapsulation are classical. Extra coherent ports for matrix generation or either expansion tag fall outside this theorem.

## Main bound

Let $u=n_u$ be the number of users, $n_c$ the per-user challenge cap and $N=un_c$. Let $D$ bound public depth, $Q$ count active public lanes across all layers, and $d$ cap decapsulations. Require $Q+d>0$. Let $M$ be the size of the message space, also the prekey and digest space, and $S$ the salt-space size. Write $P$ for the absolute acceptance gap of one **multi-target FrodoPKE test**. It compares encryptions of random known messages to encryptions of zeros for the same $N$ slots. All user keys, expansion tables and simulated random choices are averaged inside each branch. The test sees the published keys and ciphertext bodies and can use the shared expansion in its simulation.

Let $\kappa$ be the probability of duplicate public keys. Let $L$ be the extraction loss defined below, and $C$ the cost of changing a single challenge issuance. The [concrete monitor](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgress.lean) and **source_cca_bound_by_pke** give the following bound on the absolute difference in acceptance probabilities between real and random keys.

$$
\begin{aligned}
\mathrm{Adv}_{\rm CCA} \le{}&
4\sqrt{(D+d)(2Q+2d)\left(P+\frac{1+\binom N2/S}{M}\right)}
+\kappa+\frac{\binom u2}{M}\\
&+2L(u,3Q+N,d)+2N C(2Q+d+N)+\frac{\binom N2}{MS}.
\end{aligned}
$$

[multiGame_joint](FrodoSecurity/Selector/QuantumJoint.lean) states the result on the library's **QuantumMultiSource.multiGame** for the compiled parallel strategy. It takes the smaller of the CPA and seeded-design estimates inside the square root, and bounds $\kappa$ by $\binom u2(2^{-k}+2^{-\gamma})$. Here $k$ is the length of the secret noise seed in bits and $\gamma$ is the checked block point-mass exponent. In profile order $(640,976,1344)$, these pairs are $(256,10240),(384,15616),(512,10752)$. This term counts users only. At $u=2^{32}$ the [exact pair count](FrodoSecurity/Selector/DuplicateQuantum.lean) gives $\kappa<2^{-193},2^{-321},2^{-449}$ respectively.

The [smaller profiles](FrodoSecurity/Selector/QuantumSmaller.lean) and [1344 profile](FrodoSecurity/Selector/Quantum1344.lean) use $u=2^{32}$, $D=Q=3w$ and $d=w$. Each row has its own CPA test and budget.

| Standard profile | $n_c$ | $w$ | Upper bound on CCA advantage |
|---|---|---|---|
| 640 | $2^5$ | $2^{32}$ | $2^{37}\sqrt P+2^{-26}$ |
| 976 | $2^{32}$ | $2^{64}$ | $2^{69}\sqrt P+2^{-26}$ |
| 1344 | $2^{64}$ | $2^{64}$ | $2^{69}\sqrt P+2^{-24}$ |

**Only 1344 uses the full large example.** At $n_c=w=2^{64}$ the 640 profile has $M=2^{128}$. Even if $P=0$ and no salts collide, the direct reduction pays at least $4\sqrt{(4w)(8w)/M}=4\sqrt{32}$ for guessing. For 976 the extraction estimate with the Table 4 failure bound already exceeds one through $16(3Q+N+d)^2 u\delta_{\rm tab}$. These limitations concern the proof. The table prices the reduction, and leaves the CPA gap and running time open. In particular the 1344 row requires $P$ below about $2^{-138}$ to improve on the trivial bound.

## One extraction comparison for all slots

`Figure5MeasuredMulti.source_eq_multiGame` and `lowered_eq_multiGame` identify the represented adaptive controllers with the existing honest `QuantumMultiSource.multiGame` (opposite Boolean polarity for `randomKey`). The tape equality preserves interleaving, cap checks, and local refusal: the challenge ciphertext is refused only under the user to whom it was issued. A challenge costs one real read of the same $G_2$ table used by public operations and decapsulation. The privately measured answer is reset before the adversary continues.

`Figure5MeasuredMulti.Parallel.source_cca_bound_by_joint_sim` proves
\[
  |P_{\mathrm{real},1}-P_{\mathrm{real},0}|
  \le |P_{\mathrm{sim},1}-P_{\mathrm{sim},0}|+2 L(n_u,3Q+n_un_c,q_D).
\]
$Q$ sums the active public lanes across layers. $L(u,g,d)$ is `QuantumDecapInstrument.MeasuredComparison.jointBranchLoss`:
\[
 d(g+d)\,4\sqrt{2\,\varepsilon_{\rm seed}} + 4d\sqrt{\varepsilon_{\rm seed}}
 + 8(g+d)^2u\,\delta_{\rm tab} + \varepsilon_{\rm exc}.
\]
Here $\varepsilon_{\rm seed}$ is `seedMass`, $\delta_{\rm tab}$ is `tableFailureMass`, and $\varepsilon_{\rm exc}$ is `exceptionalBound` for expansion. The stopped event includes any receiving key on one shared run; key-failure events need not be independent. The hard term has coefficient one. The companion `source_sim_gap_of_issuance` uses a proved global issuance cap $c$ instead of $n_un_c$ and counts `b.totalQueries + c` in its one-branch bound.

## Parallel monitoring with adaptive controls

`QuantumParallel.Shared.compare` bounds the difference by $2\sqrt{D h}$ for two worlds with the same adaptive instruments on the full entangled state, where $h$ is the first-hit probability of their common marked reference execution. `compare_from` adds explicit initial-state distances; `Shared.union_bound` bounds $h$ by four times unmonitored exposure. `Shared.portLayer` illustrates the local agreement property for an actual typed port on a shared database. The typed-port instance is in the basis where the ordinary `Sequence.query` is a permutation; it does not identify ordinary tables with the private extractor’s compressed state.

The `Figure5MultiParallelCPA.Controlled` corollaries use the library's actual all-slots CPA programming. The single mark-blind recovery run has success probability at least $h/(4Q)$ when $Q>0$. The blinded monitor costs at most $4Q\eta/|\mathcal M|$ plus the salt-multiplicity tail, where $\eta$ bounds the number of slots per salt. This is not a recovery proof for the actual adaptive CCA game.

## When simulated decapsulation reads a programmed final hash

`QuantumDecapInstrument.Measured.simInput_replay_cases` includes both ways to query the final address of a challenge: the same ciphertext with the challenger’s prekey returned by a validated candidate, or with that prekey as the receiver's fallback. Only the returned key is observed; the hash input is not measured. `branch_sim_switch_l2` shows that the squared distance of the full outcome instrument, on the **same** post-extraction reference state, is exactly twice the disagreement mass.

`adaptive_mean_sim_switch` changes only the final hashes used in simulated replies, for an entire adaptive measured tree. Its charge on a normalized reference input is $2q_D\sqrt{2m/|\mathcal M|}$, with $m$ the maximum multiplicity of a complete salted ciphertext in the challenge family. The fixed reference tree, hash, ciphertext family and state must be independent of the hidden uniform prekeys. It neither assumes that the planted challenge table has that independence nor changes the public oracle in this hop.

`QuantumDecapInstrument.CrossUserFrame.compressed_frame` gives branchwise frame compatibility for a vacant reference cell and a planted answer outside this receiver's `targetFiber`. `compressed_frame_agree` also checks support-sensitive final-hash equality. `compressed_frame_replay_l2` gives the exact twice-disagreement formula when those hashes differ, on the actual framed state. Different receiver digests or salts imply an empty target fiber at that address (`wire_fiber_empty_of_digest_salt`). Even a safe planted answer is not sufficient for a common control: `fallback_replay_on_empty_frame` gives a checked fallback-collision counterexample from a blank compressed database.

## Adaptive issuance on the shared table

`Figure5MeasuredMulti.issuedGame_eq_simulated` gives the exact acceptance law for the honest-read issuance model. It replaces the private read/measure/reset block with an ordinary-cell projection and defers the independent message, salt and dummy-key draws until each slot is issued. It does not condition away correlations between the prechallenge state and the existing table. The same extracted decapsulation and per-receiver refusal are retained.

`simulated_issued_gap` then changes **every issued** $G_2$ read to an independent uniform answer and a compressed-cell frame on that shared table. Each branch costs at most $c C(B)$, with a proved issuance cap $c$, $B=b.q+q_D+c$, and
\[
 C(B)=2\sqrt{\frac{4}{|\mathcal Y|}+\frac{8B}{|\mathcal M|\,|\mathcal S|}}.
\]
Here $\mathcal Y$ is the space of $(\mathrm{seedSE},k)$ pairs. The comparison applies at the actually reached histories, including those determined by earlier decapsulations or challenges. It charges earlier issuances and simulator rereads to the compressed support budget. It changes only the issuance instruments, not the final-hash tables or the ciphertext refusal rule.

`Figure5MeasuredMulti.Parallel.source_cca_bound_by_issued` combines the two hops directly for the parallel adaptive source. With $c=n_un_c$ its bound is the framed experiment's branch gap, with coefficient one, plus $2 L(n_u,3Q+c,q_D)+2c C(2Q+q_D+c)$. The depth $D$ remains in the controller certificate; this inequality does not give a depth-sensitive bound on the remaining framed-game gap.

## Joint programming and recovery

`framed_eq_taped` makes the entire private prospective tape independent before the controller runs. Unused entries are never published. `QuantumJointProgramming.mean_program` exchanges the final-hash cells with an independent key tape by one sequence-free bijection of the **whole** table and tape. This law applies to a score that uses the rewritten table both publicly and inside the real extracted simulator. It does not require the reprogrammed cells to have been unqueried. `Parallel.source_cca_bound_by_programmed` bounds the authentic branch gap by the programmed framed branch gap with coefficient one, the two prior losses, and
\[
  \frac{\binom{n_u n_c}{2}}{|\mathcal M|\,|\mathcal S|}.
\]
The additional term pays for collisions of prospective final addresses, using the salt/prekey projection. The random branch is unchanged. `installed_answer_safe` proves a local derivation-fiber invariant under distinct receiver digests: for the issuing receiver it uses the history of that user's ciphertexts, and for another receiver it uses the distinct digest, even when the other receiver submits the same ciphertext. The digest birthday bound retains duplicate-PK probability separately. No distinctness of fixed-Gen outputs is presumed.

`MultiFrame.sim_replay_l2` transports the final-hash disagreement energy back to the **unframed** state, with exact squared error twice its unframed disagreement mass, under local fiber safety and reference vacancy. The stronger `SimFactor.decapLocal_world` needs only local fiber safety, for all incoming kets. Its reference monitors the full private branch if the extractor selects an installed address, and otherwise monitors the actual final address before the ordinary key measurement. The underlying simulated decapsulation does not refuse at either mark. The continuation sees only the returned key.

`QuantumParallel.Shared.Transport.compare` compares two aligned worlds with adaptive controls. Its bound is $2(\sqrt{D h_{\rm pub}} + \sqrt{q_D h_{\rm decap}})$ for the common all-miss execution, with $h \le 4$ times the unmonitored exposure. `AddressClock.transport_recovery` returns one ordinary address in a single run, chosen by a mark-blind clock, with success at least $h/(4Q_{\rm clk})$ for a positive cap $Q_{\rm clk}$ on charged address positions and the stated local coverage. It reserves distinct positions for private extraction and the final reply without changing the ordinary adversarial transcript.

The concrete `SimAddressClock` and `BatchAddressClock` adapters identify the decapsulation and batch labels. The decap stage and its labels are independent of the installed cells and marked sets; its typed final label serializes to the selected `simInput`. The batch uses the actual typed G₂/F ports and reserves two positions per active lane; it covers even their dummy addresses on other tags. `AlignedDatabase` proves the basis-change isometry and typed-read transport off the marked address on arbitrary incoming kets. `MeasuredBatchTransport` defines the actual three-port serialization and proves lane-wise miss preservation. The [batched identity](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgressCarry.lean) is **carry_public**. `Figure5ClockBlind.actual_marks_subset` covers the true marked family with its message/salt and salt/prekey projection, and `recovery_le` checks the multiplicity bound for a reference independent of the hidden message and prekey tapes.

`Figure5SharedExpansion.shared_to_independent` couples honest public keys and bodies to actual rows of the shared table before removing the hidden noise-row patches from the scanner. For a seed-address-blind reference with compressed occupancy cap $B$, $N=n_un_c$ prospective encryption slots, and $\varepsilon=1/|\mathrm{SeedSE}|$, the loss is
\[
 \left(\binom{n_u}{2}+\binom{N}{2}\right)\varepsilon
       +2Nq_D\sqrt{(12B+16)\varepsilon}.
\]
`seeded_reference_event_gap` adds one column-test and one row-test advantage for the fixed-Gen seeded designs. The seed-blind reference may score a terminal inspection of the private extraction label or of the selected final-hash input (`TerminalInspection`). These are stopped tester operations, not extra data returned by ordinary decapsulation, and the same transfer bound holds. A separate uniform-matrix tester does not identify those fixed matrices with uniform matrices.

## The stopped adaptive tester is now exact

`FullClock.clock_fits` and `FullClock.clock_covers` certify the actual adaptive control tree for a stated public `BatchWitness`. Each active public lane reserves two clock positions, each legal simulated decapsulation reserves two, and a receiver-local refusal reserves none. Only the proof-side tree takes frames or marks. If $R$ is the probability that this ordinary clock emits a marked address, `FullClock.score_gap_by_clock` gives
\[
 |P_{\mathrm{aligned},1}-P_{\mathrm{aligned},0}|
 \le 4\sqrt{(D+q_D)(2Q+2q_D) R}.
\]
These are the scores of the two aligned worlds. The concrete witness and the connection to the framed interpreter are supplied below.

`StoppedClock.compile_score` gives exact acceptance at every clock index on the actual shared $G_2$ register, in ordinary coordinates. At a public stop the tester runs only the prepare gate and reads the selected address. At a simulator stop it scores either the actual private extraction index or the raw final-hash input (including fallback). Otherwise the same ordinary key-only continuation runs. `compile_fits` charges at most $Q+q_D$ compressed touches and $q_D$ decapsulations, and `compile_occurrences` sums these exact scores over precisely $2Q+2q_D$ positions. `recover_compiled_mean` identifies the probability of the terminal clock event with the normalized mean of those same scores. The compiled reference has no decoder matrix or hidden expansion seed input.

`fromLabels_shared` identifies the public keys and bodies fed to the compiled tester with the actual Figure 5 publications under the same raw expansion table; fallbacks, salts and candidate keys are passed unchanged. `seeded_clock_gap` instantiates `randomized_seeded_reference_gap` with the compiled uniform stop: the two hardness terms are differences of **mixed acceptance probabilities**, not a sum over individual stops. `Figure5ClockBlind.ideal_recovery_mean` erases the message mask in the ideal label law before averaging the hidden tapes, then bounds the resulting clock's marked probability by
\[
 \frac{\eta}{|\mathcal M|} +
 \frac{\binom{n_u n_c}{\eta+1}}{|\mathcal S|^\eta}.
\]
This is an upper bound for clocks with the specified public-only inputs. It neither assumes that the framed real state is blind nor conditions away the salt tail. `digestBadMass_le` instantiates the digest birthday bound with **actual** fixed-Gen registrations and an explicit duplicate-key term.

## Connecting the monitor and the test

**Public batches.** The monitor measures one union of all active marks per layer. [JointProgressBatch](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgressBatch.lean) proves that each lane keeps the entire unmarked subspace invariant. All lanes therefore commute with the stack of programmed cells on that subspace, including repeated addresses. Conjugation by this stack gives the exact framed batch on arbitrary states. The resulting [concreteAlignment](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgress.lean) discharges the earlier local hypothesis. The strategy supplies the usual resource bounds.

**Averaging.** [ScoreProgressTapes](FrodoSecurity/SecurityProofs/Quantum/Figure5/ScoreProgressTapes.lean) transports the original joint tape law to the stopped test. It retains the shared expansion and the correlation between keys and challenges. The [direct CPA test](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgressTest.lean) then bounds the dummy branch by averaging the maximum salt occupancy. One plus the number of equal-salt pairs bounds this maximum, giving $(1+\binom N2/S)/M$.

**Seeded designs.** The [alternative theorem](FrodoSecurity/SecurityProofs/Quantum/Figure5/JointProgressSeeded.lean) replaces $P+(1+\binom N2/S)/M$ by [sourceClockCost](FrodoSecurity/SecurityProofs/Quantum/Figure5/ScoreProgress.lean). For a salt multiplicity threshold $\eta$, it adds $\eta/M+\binom N{\eta+1}/S^\eta$, the shared-expansion coupling loss, and two absolute differences of mixed acceptance probabilities. These two tests change the key and encryption designs. They retain the fixed seeded generator. They require their own hardness assumptions and do not instantiate the classical uniform-matrix Gaussian theorem.

## Replay

From the FrodoSecurity directory, use the pinned Lean 4.36 toolchain.

    lake build Selector.QuantumJoint Selector.QuantumSmaller Selector.Quantum1344
    python3 -B Tests/review_dependencies.py --inventory

The paper entry points and annotated PDF retain the earlier full-oracle scope. The new bounds are supplemental.
