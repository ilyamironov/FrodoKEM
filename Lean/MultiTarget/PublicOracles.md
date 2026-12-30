# Public noise expansion in the security reductions

This note connects the [paper](FrodoKEM-CCA-CPA-theorems.pdf) to the Lean statements listed in the [proof guide](README.md#formal-verification). Equations (2) and (3) in these notes are (5) and (6) in the current paper. The earlier frequency test and the one-shift test in (9) are different distinguishers. The current computational column uses the [one-shift argument and Appendix A inputs](one_shift/README.md). In the transfer argument below, the independent-noise maximum denoted by $\delta(u)$ is $B_{\mathrm{fresh}}$ in (7) of the current paper.

The [resource analysis](resources/README.md) prices the induced CPA tests in these two reductions. It covers both orders of a classical overlap and both quantum modes. The price of implementing the shared oracle is separate from the query count.

## Which randomness is shared?

A single public random oracle $T$ expands noise seeds for every user. In the salted construction the first byte is 0x5F in key generation and 0x96 in encryption. Call these restrictions $T_{\rm key}$ and $T_{\rm enc}$. They are independent. Repeated queries at the same address, including queries made by different users, have identical answers. The matrix setup is independent of this oracle.

The KEM adversary can also query the independent digest, derivation and final-hash oracles $G_1,G_2,F$. The PKE setup has no use for those functions. A PKE distinguisher can sample them itself when simulating the KEM. The PKE challenger already uses $T$ to create the public keys and challenge ciphertexts. Resampling it would generally change their joint distribution. The induced CPA distinguishers in this note receive the full table $T$. This is stronger than allowing them only a small number of queries. An application to a time-bounded CPA assumption must account for the simulation.

The selection game gives the adversary the public keys and access to the setup. Only the computational bound charges queries capable of reading the key-generation part of $T$. The game gives no auxiliary information about the hidden key seeds. Its adversary must be one algorithm for all setups. Oracle-dependent preprocessing and initial state preparation count toward the query cap. The cap holds on every path, including simulated histories. An XOR query in superposition over the two prefixes costs one key query if it can read the key domain. The bound permits unrestricted access to the encryption domain.

## Conditioning in the quantum CCA proof

Fix the public matrix setup and $T$. A direct query to $T$ becomes a known unitary. Absorb it into the local gates of the adversary, leaving its three transform oracles unchanged. The typed XOR queries have padded answers. The transform query count $Q$ and the decapsulation count $q_D$ are unchanged. If the interface combines transform and expansion into a controlled call, split it into the two commuting controlled calls and count each domain potentially accessed. The argument also applies to inverse queries. For the statistical bound there is no need to limit the number of direct expansion queries.

The fixed-setup proof in [SelectedEnd.lean](lean/SelectedEnd.lean) gives a bound for each mode with a *signed* CPA difference. Let $\theta$ denote the entire outer setup, including keys. For a fixed mode, write $d_\theta$ for the conditional CCA difference, $e_\theta$ for the non-CPA loss and $a_\theta$ for the signed CPA difference in the orientation used by the proof. With the nonnegative multiplier $\lambda$ and guessing term $g$ of that mode,

$$
|\mathbb E d_\theta|\le \mathbb E|d_\theta|
 \le \mathbb E e_\theta + \lambda\mathbb E a_\theta +g
 \le \mathbb E e_\theta + \lambda|\mathbb E a_\theta|+g .
$$

Both CPA procedures can implement the same rule at every $T$ because $T$ belongs to their input, as in [SignedView.lean](lean/SignedView.lean). They resample the digest oracle and private fallbacks independently. Thus the last absolute value is the advantage of one CPA distinguisher per mode. The argument does not choose a sign or a mode using the secret key. Apply the inequality to each mode and take the minimum after averaging, as in [PublicSigned.lean](lean/PublicSigned.lean) and [PublicJoint.lean](lean/PublicJoint.lean). The failure expression is concave in the selected probability because $(a\sqrt{x}+b)^2$ is concave for $a,b\ge0$. Jensen's inequality replaces this probability by its mean.

## From the full reductions to (2) and (3)

The [classical reduction](../FrodoSecurity/SecurityProofs/Figure5/WeightCCA.lean) and [quantum reduction](lean/PublicJoint.lean) apply to the games in Section 2. Separate Lean lemmas check the [classical arithmetic](lean/ReleaseClassical.lean), the [sharper one-pass estimate](lean/ReleasePhase.lean) and the [quantum arithmetic](lean/ReleaseQuantum.lean). The argument below identifies their inputs. In particular, it explains where to apply the sharper monitor estimate in the quantum reduction. This substitution through the intermediate game comparisons is a written argument. The original game theorem still uses the original phase estimate.

### Common estimates

Let $N=uc$, $M=2^\ell$, $H=\binom N2$, $U=\binom u2$ and $\tau=1+H/M^2$. For all salted profiles $R=\Sigma=M^2$. Write $p$ for the PK-FAIL success probability of the relevant selector and $d=q_D$. The IND advantages are at most one, so it suffices in each proof to consider a proposed right-hand side below one.

Write $\eta$ for an upper bound on $(\max_x\chi(x))^{n\bar n}$ and $\beta=2^{128}R^2\eta$. Use the [sampler exponents](../FrodoSecurity/SecurityProofs/Figure5/ExpansionExponents.lean) checked in [bounds.py](bounds.py). In order of increasing dimension these give $\beta=2^{-9600},2^{-14720},2^{-9600}$, so $\eta,\beta\le M^{-3}$.

Two users either share a key noise seed or use independent error matrices. Conditional on distinct seeds, fixing their secrets and one error matrix leaves at most one value of the other error matrix that makes their public keys equal. Thus the duplicate-key probability satisfies

$$
D_{\mathsf{pk}}:=\Pr[\exists\,i\ne j\colon \mathit{pk}_i=\mathit{pk}_j]
 \le U(M^{-2}+\eta).
$$

For fixed matrix seed and distinct encryption seeds the same argument bounds equality of the first ciphertext components by $\eta$, since $\bar m=\bar n$. A union bound over matrix seeds and ordered seed pairs gives $\beta$. Outside that event the probability of guessing the ciphertext for a given message and key is at most $1/R$.

### Classical bound

Put $g=q_{G_2}$, $f=q_F$ and $s=g+f+d$. For $g>0$, divide the expected number of visits to each user's digest by $g$. These are the selection probabilities of a uniformly chosen padded query position. The visit count includes repetitions. A slot that belongs to no user contributes zero, as does a run with colliding user digests. By [weighted_table](../FrodoSecurity/Selector/FigureIdentity.lean) the weighted error in the full bound is $gp$. For $g=0$ there are no visits and [reward_le](../FrodoSecurity/SecurityProofs/Figure5/WeightVisits.lean) bounds the weighted term by zero. The selector abstains in this case.

Expanding the [classical overlap terms](../FrodoSecurity/SecurityProofs/Figure5/ResidualNumbers.lean), the loss added to the CPA advantage is

$$
gp+\frac{s\tau+U}{M}
 +\frac{N(2g+f+2d)+3H}{M^3}
 +D_{\mathsf{pk}}+d(M^{-2}+\beta).
$$

We claim that the last three terms cost at most $3\tau/M$ whenever (2) is nontrivial. Indeed, $(s+3)\tau+U<M$ then implies $s\tau<M$ and $U+d\le M-3$.

* **Query overlaps.** We have $N/M\le\tau$. For $N=1$ this is immediate. For $N\ge2$ use $\tau\ge1+(N/M)^2/4\ge N/M$. Thus $N(2g+f+2d)/M^3\le2s\tau/M^2\le2/M$.
* **Challenge pairs.** The three pair terms sum to $3H/M^3=3(\tau-1)/M$.
* **Duplicate keys and ciphertext guesses.** Their total is at most $(U+d)(M^{-2}+M^{-3})\le1/M$.

The sum gives (2) for every nonnegative query budget, including zero. The lemma [classical_compact_of_overhead](lean/ReleaseClassical.lean) unfolds the Lean overlap function and proves this implication under the component bounds above. In Section 6, $s=3\cdot2^{64}$. Relative to the leading loss $gp+(s\tau+U)/M$, the increase is at most a factor $1+3/s=1+2^{-64}$.

### Quantum bound

The full theorem in [PublicJoint.lean](lean/PublicJoint.lean) is `publicCCA_joint`. References to (3) in the Lean sources denote this full inequality. Both modes use the same selector. Put $t=Q+d$. For any integer $L\ge1$ with $L^2\ge2t$, define $K_L=(4L^2-1)/3$. Use $(\lambda,G)=(2t,32t^2)$ for one pass and $(4,64K_Lt)$ for amplification. The loss added to $\lambda$ times the corresponding CPA advantage is

$$
\begin{aligned}
 &\frac{G\tau}{M}
 +8\left(Q\sqrt{2p}+\frac{d(1+\sqrt{\tau})}{M}\right)^2
 +\frac{16}{M}\left[Q\sqrt d+d(\tau+2\sqrt 2)\right]\\
 &\quad+\frac2M\sqrt{N\left(5+\frac{4(Q+N)}{M}\right)}
 +\frac{U+2(\tau-1)}{M}+D_{\mathsf{pk}}+\beta .
\end{aligned}
$$

**One-pass coefficient.** The original guessing term alone is $32t^2\tau/M$. To retain the coefficient $32$ after collecting the other terms, apply the following estimate to the same monitor before averaging.

Fix the setup, the message tape and the common reference circuit. Write $h$ for the probability that the monitor detects a match in a forward pass or on the return pass after flipping the phase on accepting outputs. Let $A$ and $B$ be the sums of square roots of the first-hit probabilities in the forward and return passes, respectively. The return pass starts with the unnormalized forward state left after no hit and the phase flip. The two sums of first-hit probabilities therefore add up to $h$. Each pass has at most $t$ probes, so Cauchy–Schwarz gives $A^2+B^2\le th$.

For either programmed circuit let $v$ be its final state, $y$ the common forward state left after no hit, and $P$ the phase flip. The estimates in `one_side` in [Rewind.lean](../FrodoSecurity/SecurityProofs/Quantum/Rewind.lean) give $\|v-y\|\le A$ and $|\langle v-y,Py\rangle|\le AB$. Expanding around $y$ and using $P=P^*=P^{-1}$ gives

$$
|\langle v,Pv\rangle-\langle y,Py\rangle|
\le A^2+2AB\le \tfrac53(A^2+B^2)\le \tfrac53 th .
$$

The middle inequality follows from the identity

$$
\tfrac53(A^2+B^2)-(A^2+2AB)=\tfrac16\big((2A-3B)^2+B^2\big).
$$

The original [one_side](../FrodoSecurity/SecurityProofs/Quantum/Rewind.lean) uses $2$. The lemma [phase_five_thirds](lean/ReleasePhase.lean) proves the displayed estimate. The two programmed circuits have the same $y$ and $h$. Their phase expectations are each one minus twice the probability of acceptance. Subtracting the expectations and dividing by two bounds the absolute difference of acceptance probabilities by $(5/3)th$.

For the one-pass test, let $h_0$ be the hit probability averaged over an independent uniform candidate tape for the same circuit, and put $\Delta=h-h_0$. At fixed salts with maximum multiplicity $k$, the monitor has at most $2k$ candidates per probe. The [independent-tape bound](../FrodoSecurity/SecurityProofs/Quantum/RewindSearch.lean) gives $h_0\le 8t(2k)/M$. Thus the new bound for the monitored comparison is

$$
\tfrac53 t\Delta+\tfrac{80}{3}t^2 k/M.
$$

The lemma [Trial.signed_once_sharp](lean/ReleasePhase.lean) proves the signed estimate before substituting $2k$ candidates per probe. Its right-hand side is $5/6$ times the one-pass expression in [Signed.once](lean/Signed.lean), including the signed CPA difference. It remains nonnegative even on separately charged setups. The lemma [signed_average_sharp](lean/ReleasePhase.lean) averages trials with the same bounds. To use this estimate in the game comparison, replace the one-pass inequality at each eligible trial, retaining the same charge for all other events. Average as in [SignedMean.lean](lean/SignedMean.lean) and [PublicSigned.lean](lean/PublicSigned.lean), using $\mathbb E k\le\tau$. Only after averaging do we take the absolute value of $\mathbb E\Delta$, which is the CPA advantage. We may then increase its multiplier from $5t/3$ to $2t$. Consequently the full expression above also holds with $G=(80/3)t^2$ for one pass. No other term changes. We keep the original estimate for amplification.

**Collecting the terms.** For (3) use $L=\max\{1,\lceil\sqrt{2t}\rceil\}$. The proposed loss for $N\le t^2$ is

$$
16Q^2p+\frac{\kappa\tau t^2+U}{M},
\qquad U=\binom u2 .
$$

For $N>t^2$ add $8\tau\sqrt N/M$. The digest term $U/M$ occurs exactly once in both cases. If the proposed right-hand side is below one, it immediately gives $U<M$. No separate comparison between the number of users and the number of queries is needed. Also $Q\sqrt p<1/4$ and $32t^2<M$, since all the $\kappa$ values in Table 1 are at least $32$. Thus $t\le M/32$ for integer $t$.

**Failure and extraction.** In the square the leading term is $16Q^2p$. The mixed term is at most $4\sqrt2\,d(1+\sqrt\tau)/M\le12d\tau/M$. The last term is at most $32d^2\tau/M^2\le d\tau/M$. Since $16(1+2\sqrt2)<62$, the square and extraction beyond $16Q^2p$ cost at most $(16Q\sqrt d+75d)\tau/M$.

**Challenges and collisions.** With $x=N/M$ and $Q\le M/32$,

$$
5+\frac{4(Q+N)}M\le 6+4x\le9\tau^2 .
$$

For $N\ge2$, use $\tau^2\ge1+x^2/2$ and $6+4x\le9(1+x^2/2)$. For $N=1$, use $x=1/M$. Thus the challenge seed term is at most $6\tau\sqrt N/M$. Also $M(D_{\mathsf{pk}}+\beta)\le1+2/M\le2$. Including the repeated pairs, the total for these terms is bounded by $(6\sqrt N+2)\tau/M\le8\tau\sqrt N/M$. The digest term has already been accounted for. If $N\le t^2$ this costs at most $8t\tau/M$. Otherwise the separate correction covers it.

**Choosing the constants.** Beyond $16Q^2p$, $U/M$ and the correction when needed, the coefficient of $\tau/M$ is at most

$$
G+16Q\sqrt d+75d+8t .
$$

In [quantum_compact](lean/ReleaseQuantum.lean), the premise named `full` is the expanded inequality with $B=\lambda\operatorname{Adv}^{\mathrm{IND\text{-}CPA}}$ and the refined one-pass term. The hypothesis on $\tau$ expands $\binom N2$ as $N(N-1)/2$. The [challenge and collision lemma](lean/ReleaseChallenges.lean) proves the preceding estimate for these terms. The [coefficient lemmas](lean/ReleaseCoefficients.lean) use
$$
G_{\rm one}=(80/3)t^2,\qquad
G_{\rm amp}=\frac{64(4L^2-1)t}{3}
 \le \frac{512}3t^2+\frac{512}3 t\sqrt{2t}+64t .
$$
The following cases cover the integer budgets.

* For $t\ge2^{26}$, use $\sqrt d\le t/8192$ and $\sqrt{2t}\le t/4096$. With $Q,d\le t$ these yield coefficients at most $32$ and $171$.
* For $3\le t<2^{26}$ use $\sqrt d\le t$ and $\sqrt{2t}\le5t/6$. For $t=2$ substitute $L=2$ directly. The coefficients $100$ and $400$ suffice in both cases, even with the original one-pass term $32t^2$.
* At $t=1$ the product $Qd$ vanishes. The mixed term and $16Q\sqrt d$ are zero, leaving $63d$ in place of $75d$. Thus $80/3+63+8<100$ and $320+63+8<400$.
* At $t=0$ only the digest term and the separate correction remain.

The independent calculation in [bounds.py](bounds.py) uses $16Q\sqrt d\le 32t^{3/2}/(3\sqrt3)$ by arithmetic–geometric mean on $Q/2,Q/2,d$. At $t=1$ it checks the original one-pass coefficient by bounding the residual more tightly when $N=1$.

**Precision in Table 4.** The comparison here uses the original full bounds as the baseline. All rows have $t=2^{66}$ and $N\le t^2$. The printed one-pass loss lies between the sharpened full loss and the original full loss. For amplification the chosen $L=12{,}148{,}002{,}000$ satisfies $4L^2-1\ge8t$. The full loss is at least $16Q^2p+U/M+(512/3)t^2\tau/M$. The ratio of the compact to full amplified losses is at most $171/(512/3)=513/512$. This increases the loss by less than $0.003$ bits, as $513^{1000}<2^3\,512^{1000}$. The [numerical check](bounds.py) verifies the quadratic identity by comparing coefficients, checks the endpoints and compares all printed entries with the original full bounds.

## One selection experiment suffices

Pick a fair challenge bit and a uniform position among $Q$ padded transform calls. Run the public reference simulation forward up to that position. The simulator samples a digest function, prekeys, fallback keys, final hash, random messages, salts and dummy session keys. Its seed-oracle register starts in a uniform superposition over functions. Challenges use public encryption. For decapsulation it measures matching re-encryptions while masking issued challenge inputs. A miss uses the fallback with the same complete ciphertext. The precise branching operations are in [ForkOutput.lean](../FrodoSecurity/Selector/ForkOutput.lean) and [SeedOnly.lean](lean/SeedOnly.lean).

Each transform call decomposes into three controlled calls. At the chosen position measure the address of the controlled $G_2$ call. The compiled address is zero outside the $G_2$ branch, so a registered zero digest must be treated by the same rule as every other digest. Return the registered owner and message zero. Resolve ties by one fixed choice. Abstain for an unknown digest, a position never reached or $Q=0$. The sum of the squared branch norms with each measured address divided by $Q$ gives exactly the weights of [Weighted.lean](lean/Weighted.lean) and [OwnerTrial.lean](lean/OwnerTrial.lean). Averaging the fair bit gives [JointPick.lean](lean/JointPick.lean). A measurement at the selected position cannot change the preceding prefix.

Only the original adversary's direct calls can read $T_{\rm key}$ in this simulation. Public encryption, challenge generation and the re-encryption comparisons use $T_{\rm enc}$. Hence $b_{\rm key}\le q_{\rm XOF}$, where the latter counts the adversary's direct expansion queries. The classical selector also needs only the original adversary's key-domain calls. The quantum CPA amplification repeats an operation or its inverse, whereas the selection experiment runs just one forward prefix.

The earlier lemma `pick_enc_eq` applies when the adversary never queries the key table directly. For general strategies, `SourceCounted.of_tagged` in [PublicProgram.lean](lean/PublicProgram.lean) turns a bound on direct calls to the combined oracle into a key-domain budget. The initial state must be independent of the hidden table once the displayed keys and encryption table are fixed. A program that uses oracle queries for state preparation charges them as part of the program. The same control tree works across all key tables. In [PublicXor.lean](lean/PublicXor.lean) a query whose address is a superposition of both domains costs one. An encryption-only operation is free for this budget.

## Comparing the real table with independent noise

Write $R=2^{2\ell}$. For key $i$, let $r_i$ be its failure probability with independent encryption noise. Let $\widehat r_i$ be its mean over the $R$ entries of $T_{\rm enc}$. All error events are independent of the chosen message for fixed noise. Use $\delta(1)$ for the one-user upper bound and $\delta(u)$ for a bound on the expected maximum of the independent-noise rates for $u$ keys. The statistical bounds in the PDF also cover the shared-table experiment.

**Encryption seeds.** Conditional on the key, the $R$ indicators have mean $r_i$ and are independent across seeds. Consequently

$$
\mathbb E\max_i|\widehat r_i-r_i|
\le \sqrt{\sum_i\mathbb E(\widehat r_i-r_i)^2}
\le \sqrt{u\delta(1)/R}.
$$

This comparison is uniform in the chosen index. It needs no independence across users and permits selection after seeing the entire encryption table.

**Repeated key seeds.** The repeat probability is at most $\binom{u}{2}/R$. Conditional on any pattern of repeats, at most $u$ independent key-noise buffers occur. The fresh error rate depends only on the secret and error matrices. Thus the expected maximum conditional on that pattern is at most $\delta(u)$. Charging the full rate on this event costs at most $\delta(u)\binom{u}{2}/R$.

**Distinct key seeds.** Condition on distinctness. Draw independent key buffers, compute the public keys from them, and independently draw a reference key table. Overwrite $u$ distinct hidden locations in the reference table with the corresponding buffers, using a uniformly random injection. This produces exactly the real conditional law. Fix the buffers, public information, reference table and other independent randomness. Only the injection remains random. An individual location belongs to the hidden set with probability $p=u/R$.

For classical access the transcript agrees with the reference transcript up to the first hit. For $b$ reads the reference addresses hit the hidden set with probability at most $bp$ by a union bound. No conditional independence of later reads is needed.

For quantum access use address-preserving XOR queries. Purify the measurements, order parallel calls and pad to $b$ queries with inactive controls. Write $O$ and $O'$ for the reference and modified calls at a given step. The difference $D=O'-O$ satisfies $D=PDP$ and $\lVert D\rVert\le2$, where $P$ projects onto the active hidden addresses and $\mathbb E P\preceq pI$. In particular $\lVert\mathbb E D\rVert\le2p$, by applying Cauchy–Schwarz to the two projected vectors in each matrix element.

Let $\psi_j$ be the reference state and $e_j$ the modified state minus the reference state after $j$ calls. Both start from the same state. With $U_j$ the next placement-independent operation,

$$
e_{j+1}=U_j(O'e_j+D\psi_j),\qquad
r'_j=(\mathbb E\lVert e_j\rVert^2)^{1/2}\le2j\sqrt p .
$$

The second inequality follows by the triangle inequality in mean square and $\mathbb E\lVert D\psi_j\rVert^2\le4p$. For each fixed unit vector $v$, the inequality $|\mathbb E\langle v,D e_j\rangle|\le2\sqrt p\,r'_j$ follows from Cauchy–Schwarz. Expand $O'e_j=Oe_j+De_j$ to get

$$
\lVert\mathbb E e_b\rVert\le\sum_{j=0}^{b-1}(2p+4jp)=2b^2p .
$$

For the analysis only, divide the selected fresh failure rate by $m=\max_i r_i$, assigning zero to abstention. If $m=0$ the comparison is immediate. Otherwise the resulting payoff is represented by an effect $0\preceq A\preceq I$ independent of hidden locations. Subtract $I/2$ from the effect, which leaves the difference of expectations unchanged. Its norm is now at most $1/2$. Expanding the two quadratic forms bounds the absolute change in mean payoff by

$$
\lVert\mathbb E e_b\rVert+\tfrac12\mathbb E\lVert e_b\rVert^2\le4b^2p .
$$

Multiply back by $m$, then average the buffers using $\mathbb E m\le\delta(u)$. The secret rates never enter the algorithm. Adding the three contributions gives $L_T$ in (7). The reference selection rate is bounded in Section 5. [SeedPrefix.lean](../FrodoSecurity/Selector/SeedPrefix.lean) proves the abstract quantum transfer inequality. The theorem `publicPick_coherentAccess` in [PublicPrefixAverage.lean](lean/PublicPrefixAverage.lean) realizes the selector as a mixture of measured prefixes with this same budget. [CoherentTransfer.lean](lean/CoherentTransfer.lean) applies the query estimate to every subset of users and integrates against the failure rates. This avoids an additional factor of the number of users.

## Matrix generation and the DLWE convention

Theorem 3 uses a random-matrix oracle. The SHAKE row corollary in [PublicEnd.lean](lean/PublicEnd.lean) uses the earlier frequency test. The optional AES and uniform-secret variants below are mathematical observations outside this release's Lean audit and do not enter the tables. The target public seed is obtained by sampling $z$ and evaluating $h(z)$ just as in key generation. Install the uniform DLWE matrix at that entry before any query. Other entries are independent. Reusing a seed reuses the same matrix, even for other users. This preserves the joint law for fixed or independently sampled $h$.

* **SHAKE in the random oracle model.** In Algorithm 4, lift each matrix entry to an independent uniform 16-bit representative of its residue modulo $q$. Set the distinct row inputs to the resulting strings. This is exact because $q$ divides $2^{16}$.
* **AES in the ideal cipher model.** In Algorithm 3, group the lifted words into $v=n^2/8$ blocks of 128 bits. Output a fixed bit if any block repeats. Otherwise extend the distinct blocks to a uniform permutation at that seed. Success has probability $p_{\rm Gen}=\prod_{j=0}^{v-1}(1-j/2^{128})$ in both DLWE branches. Given success the blocks have the ideal-cipher law. The distinguisher's signed difference is multiplied by $p_{\rm Gen}$, so use $\operatorname{Adv}^{\rm nf\text{-}dlwe}/p_{\rm Gen}$ in (4). For the same numerical table the sufficient threshold is $p_{\rm Gen}/(2u)$.
* **Fixed implementations.** The CCA-to-CPA inequalities and statistical bounds allow a fixed generator. The DLWE argument requires the stated idealization. Its simulation cost, including coherent oracle simulation, belongs to the induced distinguisher.

The [FrodoKEM paper](https://doi.org/10.62056/ayivom2hd) defines both DLWE conventions in Definition 14 and uses normal form for concrete estimates. Its Theorem 4 also allows the optional substitution

$$
\operatorname{Adv}^{\rm nf\text{-}dlwe}_{n,n,q,\chi}(\mathcal D)
\le \operatorname{Adv}^{\rm dlwe}_{n,2n+\kappa,q,\chi}(\mathcal D')+2^{-\kappa}
$$

for positive integer $\kappa$. This conversion changes the secret law and sample count. The error law stays $\chi$. Using a rounded Gaussian estimate would separately require a noise-distribution comparison and a cost model for the complete distinguisher. No such estimate is used as a certified advantage in the numerical comparison.
