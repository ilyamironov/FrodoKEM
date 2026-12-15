# Public-key selection in the GHS25 reductions

[Pages 6–7 of the summary](GHS25.pdf) use fresh sampler words. This note gives the hypotheses behind that calculation and the extra terms for a shared ideal expansion table. The [numerical certificates](Correctness/README.md) supply the inputs for the three Frodo profiles.

## From one key to many users

Draw $u>0$ independent honest key pairs. Let $p_i$ be user $i$'s worst-message probability of decryption failure with fresh encryption coins. Let $s_i$ be the probability that the public simulation selects user $i$ given the public keys. Abstention gives $\sum_i s_i\le1$. The selected rate is

$$
\delta_{\rm sel}=\mathbb E\left[\sum_i s_i p_i\right]
\le \mathbb E[\max_i p_i].
$$

[PublicFailure.secure](../FrodoSecurity/Selector/PublicFailure.lean) states a property of one public key. For every allowed filter with acceptance probability $f(pk)\in[0,1]$, let $p$ be that key pair's failure rate. A bound $\Delta$ must satisfy

$$
\mathbb E[f(pk)]\le 1/u
\quad\Longrightarrow\quad
u\,\mathbb E[f(pk)\,p]\le\Delta.
$$

The filter commits before the fresh draw. For FrodoPKE, `joint_message` permits any public message, including zero. To apply `selected_of_secure`, place the supplied key in a uniform slot, generate the other keys and accept only when the selector reports that slot. The acceptance probability is at most $1/u$ and the scaled joint score is exactly $\delta_{\rm sel}$. Key generation must succeed, and the allowed class must cover the entire simulation and the other keys.

**Reduction to decisional learning with errors (DLWE).** Assume independent uniform public matrices and the specified sampler law. Let $\delta_*$ denote the [frequency certificate](../FrodoSecurity/Selector/Frodo.lean) coefficient. Let $e_{\rm sel}$ bound the absolute acceptance gaps of the plain single-column test and its shifted versions at all active frequencies. The tested column uses the original noise law. Then `frodo_secure` gives $\Delta=(1+2u e_{\rm sel})\delta_*$ if the gap bound holds for every allowed filter. The [direct selector proof](../FrodoSecurity/Selector/Frodo.lean) can instead use just the tests induced by the specified public rule.

**Why the joint score matters.** In the separate [one-reply experiment](../FrodoSecurity/Selector/FilterBias.lean), a fair bit selects the displayed key or an independent key for one fresh failure trial. Guessing the displayed key when filter and reply agree has win bias $|\operatorname{Cov}(f,p)|$. A bound $\eta$ on that bias gives $\Delta=\mathbb E[p]+u\eta$. The binary example attains equality even with optimal processing of both bits.

## Shared ideal expansion

Key and encryption tags index $I$ and $R$ independent uniform raw tapes, respectively, with $u\le I$. A repeated label reuses its tape. Let $q_{\rm XOF}$ count adversarial full-tape lookups, including setup, controls and mixed tags. Let $N$ count challenge slots, $q_G,q_H$ bound public hash calls and $q=q_G+q_H$. Put $L_E=\min\{R,q_{\rm XOF}+N+q\}$.

Let $B_*$ bound the expected maximum of the fresh rates and $\delta_1$ the fresh single-user rate. The shared-table selected rate is at most $\Delta+C_K+C_E$ with the corrections below.

| Access | Repeated key labels and reads of hidden entries, $C_K$ | Empirical encryption rate, $C_E$ |
|---|---|---|
| [Classical](../FrodoSecurity/Selector/ClassicalTransfer.lean) | $B_*(\binom{u}{2}+u q_{\rm XOF})/I$ | $\min\{\sqrt{u\delta_1/R},L_Eu\delta_1/R\}$ |
| [Coherent](../FrodoSecurity/Selector/Price.lean) | $B_*(\binom{u}{2}+4u q_{\rm XOF}^2)/I$ | $\sqrt{u\delta_1/R}$ |

Both reductions average the absolute per-table KEM bias. They require a correct sampler and failure law, the two fresh error bounds and the indicated DLWE bounds. The following implementation conditions differ.

- **Classical implicit rejection.** [classical_counted_xof](../FrodoSecurity/Selector/ClassicalCounted.lean) requires $q>0$, separate final-hash and decapsulation caps, successful key generation and games, and one [bounded program](../FrodoSecurity/Selector/ClassicalBudget.lean) across all tables. It constructs the selector and its public rule. The proof charges $q\delta_{\rm sel}/2$ using the shared-table rate and leaves the average absolute per-table PKE bias explicit.
- **Quantum explicit rejection.** [seeded_frodo_selector](../FrodoSecurity/Selector/Source.lean) requires a [counted prefix](../FrodoSecurity/Selector/SeedPrefix.lean). For each table, label list and user, `reported` matches the measured query's output probability. On independent key tapes and an independent table, `publicLaw` matches the public rule. For every fixed input and table, `LogicalMonitor` must reproduce the unamplified plan's acceptance probability. A different arbitrary circuit for each table could encode its contents and bypass the lookup cap.

## Quantum costs

Let $q_D$ cap decapsulations, $\epsilon$ bound ciphertext point probabilities and $\tau$ bound expected peak salt multiplicity. Write $D_0=\delta_*+C_K+C_E$ and $a=2u e_{\rm sel}$. The [failure charge](../FrodoSecurity/SecurityProofs/Quantum/GHS5/FailurePrice.lean) satisfies [Price.selector_price](../FrodoSecurity/Selector/SelectorPrice.lean), which keeps the expansion corrections out of the DLWE coefficient.

$$
\Phi(x)=\left(2q_G\sqrt{2x}+2q_D(1+\sqrt\tau)\sqrt\epsilon\right)^2,
\qquad
\Phi(D_0+a\delta_*)\le\Phi(D_0)+a\Phi(\delta_*).
$$

The [selector](../FrodoSecurity/Selector/ForkGame.lean) runs once with key-tag cap $b_K=q_{\rm XOF}$. The monitor starts with challenge ciphertexts on tape. Each compressed hash call erases the old expansion and fills a new one. [Extraction](../FrodoSecurity/Selector/ForkCache.lean) reads the cache. Given at most $2q_{\rm XOF}$ direct lookups and $2q_G$ compressed reads across both traversals, a [complete pass or its inverse](../FrodoSecurity/Selector/OnePass.lean) costs at most $b=2(q_{\rm XOF}+2q_G)$ lookups.

Choose an integer $L>0$ with $L^2\ge4(q+q_D)$. The mean squared pass count $K$ equals one for a single pass or $(4L^2-1)/3$ for amplification. The [monitor's separate seed cost](../FrodoSecurity/SecurityProofs/GHSFrodo/SeedOracle.lean) before its reduction multiplier is

$$
\frac{\binom{u}{2}}{I}+\frac{\binom{N}{2}}{R}
+4Kb^2\max\{u/I,N/R\}.
$$

The source theorem also requires $R\ge4$, enough message–salt pairs for $N$ slots and an upper bound on each sampler point mass for the ciphertext-collision charge. These are ideal lookup counts. Running times, DLWE hardness at the simulated costs and security of a fixed SHAKE or AES implementation require separate analysis.
