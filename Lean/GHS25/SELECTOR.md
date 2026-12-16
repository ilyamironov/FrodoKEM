# Public-key selection in the GHS25 reductions

[Pages 6–7 of the summary](GHS25.pdf) use fresh sampler words. This note gives the hypotheses behind that calculation and the extra terms for a shared ideal expansion table. The [numerical certificates](Correctness/README.md) supply the inputs for the three Frodo profiles. Python computes all three selector coefficients. Lean separately certifies the fresh Frodo-640 value. The one-column distinguishing gaps remain assumptions.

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

## Which PKE test is charged?

With $c$ challenge slots per user, the classical bounds use the **multi-target** chosen-plaintext game for the same $u$ and $c$, with one hidden bit. Earlier versions concluded that *some* legal PKE test had enough bias. That allowed unlimited computation unrelated to the input attack. The [current reduction](../FrodoSecurity/Selector/ClassicalDirect.lean) fixes the test. For a base PKE `base`, a fixed default guess $m_0$ and attack $A$, it uses

~~~lean
Theorem8.selectorTest base c m₀ A =
  Theorem7.test c m₀ base (Theorem8.selectorSolver c m₀ A) false
~~~

On distinct public keys the solver runs `Extract.solver` on $A$. On a duplicate list it returns user zero and $m_0$. The `false` branch tests overlap of a challenge address with another challenge or a public visit, including plaintext checks. The [implicit bound](../FrodoSecurity/Selector/ClassicalCCA.lean) charges this test once and adds half the probability of duplicate keys in win bias. The [explicit bound](../FrodoSecurity/Selector/ExplicitCCA.lean) runs the same test on `passive base.enc A`. In a shared-table reduction the test is fixed separately at each table, and the bound averages its absolute bias. Oracle caps do not bound local running time. A computational assumption must cover the actual tests and the cost of simulating the selector.

## Classical explicit rejection

Let $q_G,q_H,q_D$ be the public $G$, public $H$ and decapsulation caps. Set $Q=q_G+q_H+q_D>0$. The [explicit game](../FrodoSecurity/Selector/ExplicitGame.lean) and [composition](../FrodoSecurity/Selector/ExplicitCCA.lean) use two public selectors.

- **Public log.** Choose one of the $q_G$ public $G$ slots in the simulated game. Report the user owning the requested public key. Count repeated calls as well. Unused slots, keys outside the list and duplicate key lists contribute zero. At $q_G=0$ this rule always abstains. Its selected error is $\delta_G$.
- **Passive test.** Apply the [existing overlap selector](../FrodoSecurity/Selector/ClassicalWeights.lean) to the compiled passive attack, which has at most $Q$ public hash calls. Its selected error is $\delta_V$.

The correctness contribution in win bias is $q_G\delta_G+Q\delta_V/2$. The [statistical bounds](../FrodoSecurity/Selector/ExplicitSelection.lean) permit replacing either rate by the expected worst user. For fresh FrodoPKE, the [computational bound](../FrodoSecurity/Selector/ExplicitFrodo.lean) uses separate absolute gaps $e_G,e_V$ in the one-column comparisons described above. Substitute $(1+2u e_G)\delta_*$ and $(1+2u e_V)\delta_*$ for the two rates. At $u=1$ use the single-user error. The table reports the additive loss before the gap terms and the PKE bias.

Let $n$ be the Frodo dimension and $p$ an upper bound on each sampled coefficient's point probability. The [fresh-word spread lemma](../FrodoSecurity/SecurityProofs/GHSFrodo/Spread.lean) gives $\varepsilon=p^{8(n+8)}$ for every public key. The table uses the weaker $2^{-2k}$ cap, where $k$ is the number of message bits. The decapsulation term is $q_D\varepsilon$. The key-collision charge is $3\kappa/2$ since the comparison pays $\kappa$ and the passive test pays $\kappa/2$. These constants come from the composition and need not be optimal.

The shared-table bounds below apply to the existing implicit classical and explicit quantum proofs. Extending the new classical explicit-rejection proof to shared expansion would require accounting for the public log's table reads and the conditional probability of a valid miss.

## Shared ideal expansion

Key and encryption tags index $I$ and $R$ independent uniform raw tapes, respectively, with $u\le I$. A repeated label reuses its tape. Let $q_{\rm XOF}$ count adversarial full-tape lookups, including setup, controls and mixed tags. Let $N$ count challenge slots, $q_G,q_H$ bound public hash calls and $q=q_G+q_H$. Put $L_E=\min\{R,q_{\rm XOF}+N+q\}$.

Let $B_*$ bound the expected maximum of the fresh rates and $\delta_1$ the fresh single-user rate. The shared-table selected rate is at most $\Delta+C_K+C_E$ with the corrections below.

| Access | Repeated key labels and reads of hidden entries, $C_K$ | Empirical encryption rate, $C_E$ |
|---|---|---|
| [Classical](../FrodoSecurity/Selector/ClassicalTransfer.lean) | $B_*(\binom{u}{2}+u q_{\rm XOF})/I$ | $\min\{\sqrt{u\delta_1/R},L_Eu\delta_1/R\}$ |
| [Coherent](../FrodoSecurity/Selector/Price.lean) | $B_*(\binom{u}{2}+4u q_{\rm XOF}^2)/I$ | $\sqrt{u\delta_1/R}$ |

Both reductions average the absolute per-table KEM bias. They require a correct sampler and failure law, the two fresh error bounds and the indicated DLWE bounds. **A cap on the adversary’s calls does not establish a bound on the simulator’s own lookups.** The following results differ in what they construct.

- **Classical implicit rejection.** [`classical_counted_xof`](../FrodoSecurity/Selector/ClassicalCounted.lean) assumes $q>0$, separate final-hash and decapsulation caps, successful key generation and games, and a common [query-bounded attack](../FrodoSecurity/Selector/ClassicalBudget.lean) across tables for each public-key list. From that representation it constructs the selector. Its `averagedRule` averages the public visit probabilities over one independent persistent table for both kinds of DLWE tests. The proof charges $q\delta_{\rm sel}/2$ in win bias. The separate [`classical_seeded_selector`](../FrodoSecurity/Selector/ClassicalSeeded.lean) instead assumes an implementation with two probability identities, `reported` and `publicLaw`. The repository supplies no instance of those hypotheses for that route.
- **Quantum selector.** [`seeded_frodo_selector`](../FrodoSecurity/Selector/Source.lean) requires a [query-bounded circuit prefix](../FrodoSecurity/Selector/SeedPrefix.lean). For each table, key-label list and user, `reported` equates its output probability with the measured query’s user probability. With independent key tapes and an independent table, `publicLaw` equates its output with the public rule. Lean has no construction satisfying these identities for the full simulation.
- **Quantum monitor.** [`SeededBound`](../FrodoSecurity/SecurityProofs/GHSFrodo/Main.lean) assumes [`onePass`](../FrodoSecurity/SecurityProofs/GHSFrodo/SeedMonitor.lean) at the stated lookup bound. For each fixed public input and challenge tape, one circuit must reproduce the unamplified monitor’s acceptance probability across all expansion tables. The proof derives `onePass` from [`CountedMonitor`](../FrodoSecurity/Selector/OnePass.lean) and the latter from [`LogicalMonitor`](../FrodoSecurity/Selector/Source.lean). No instance supplies the initial circuit for the full monitor. Choosing an unrelated circuit for each table could encode the table and evade the lookup limit.

Consequently the shared-table quantum costs below are conditional. The fresh-word results in the summary do not require these table witnesses.

## Standard FrodoKEM with implicit rejection

The [Figure 5 result](../FrodoSecurity/SECURITY-CLAIMS.md#public-key-selection-for-figure-5) applies the classical selector to the original two-stage key derivation. It keeps the digest, prekey and fallback sizes unchanged. Here $g$ counts direct public $G_2$ calls. Only these slots can trigger the logged-encryption failure charge. The [weighted coupling](../FrodoSecurity/SecurityProofs/Figure5/ResidualCoupling.lean) uses a public log and runs past failures and overlaps. With normalized advantage twice the win bias, the charge is $g\delta_{\rm sel}$.

**Which table entries are read?** Fix the public matrix-seed map and the public keys. The adversary must be represented by one [bounded program](../FrodoSecurity/Selector/FigureSelection.lean) across all expansion tables. It can read at most $q_{\rm XOF}$ tagged buffers. The [simulator](../FrodoSecurity/Selector/FigureBudget.lean) needs at most $N+g$ additional encryption lookups, one per challenge or public derivation slot. It caches the expansion for re-encryption. Decapsulation and the final hash add no lookups. For standard FrodoKEM-640 there are $I=2^{256}$ labels per tag. Set $L_E=\min\{I,q_{\rm XOF}+N+g\}$ and use the single-user upper bound $\delta_1=2^{-138.7}$. The classical corrections become

$$
C_K=u\delta_1\frac{\binom u2+u q_{\rm XOF}}{I},
\qquad
C_E=\min\!\left\{\sqrt{\frac{u\delta_1}{I}},\frac{L_E u\delta_1}{I}\right\}.
$$

The [table comparison](../FrodoSecurity/Selector/FigureTransfer.lean) removes the dependence between the selector and the secret sampling buffers at this cost. The [key law](../FrodoSecurity/Selector/FigureKeyLaw.lean) and [encryption law](../FrodoSecurity/Selector/FigureCell.lean) connect the byte sampler to the independent coefficient model.

**Which DLWE assumption?** Let $h$ be the shared random map from master seeds to matrix seeds and $z$ a uniform master seed. Put $A=\operatorname{Gen}(h(z))$. For independent secret and error columns $s,x$ with the Frodo sampler law and an independent uniform column $y$, the [column experiment](../FrodoSecurity/Selector/FigureJoint.lean) compares $(h,z,As+x)$ with $(h,z,y)$. It takes the absolute difference after averaging over $h,z$. The public key presents $h(z)$ and eight response columns. Repeated matrix seeds are allowed.

**A single public-seed test.** The [earlier bound](../FrodoSecurity/Selector/FigureSelection.lean) takes an absolute gap bound for the ordinary test and each shifted test. The [new comparison](../FrodoSecurity/Selector/ColumnCCA.lean) keeps the signed differences until after averaging. Both work with the exact Frodo word distribution.

1. Given a uniform public seed $a$ and its challenge column, sample a uniform master seed $z$ and a random map $h$, then [replace the entry at $z$ by $a$](../FrodoSecurity/Selector/ColumnSeed.lean). This has exactly the joint law above. The [matrix generator](../FrodoSecurity/Selector/ColumnGenerator.lean) is fixed. No conditioning on distinct public seeds is needed.
2. Let $b_j$ be frequency $j$'s contribution to $\delta_*/64$, and let $\alpha=433$ be the moment order. On frequencies where the shifted bound is used, assign weight $w_j=(1-1/\alpha)b_j/\sum_k b_k$. Give the remaining frequencies zero weight. [Young's inequality](../FrodoSecurity/Selector/ColumnTangent.lean) gives the linear term with exactly this slope. The [weights](../FrodoSecurity/Selector/ColumnWeights.lean) sum to at most one. Reject on any unused mass.
3. At frequency $j$, toss a fair coin. Run the shifted test on one branch and complement the ordinary test on the other. On a uniform column the shift preserves the law, so each such branch pair averages to $1/2$. The [absolute acceptance gap](../FrodoSecurity/Selector/ColumnContrast.lean) of the mixture is half the absolute weighted sum of the shifts' effects on genuine columns. The test receives one ordinary column and adds its own shift.

For this one gap $e$ the [fresh rate](../FrodoSecurity/Selector/ColumnFresh.lean) is at most $(1+2u e)\delta_*$. The [probability bridge](../FrodoSecurity/Selector/ColumnPMF.lean) identifies $e$ with the public-seed column game used in the FrodoPKE analysis. A bound for independent uniform matrices would require a further comparison. No runtime estimate follows from this equality.

**Dispensing with DLWE for selection.** Set the shift to zero and the moment order to two. The probability of selecting the embedded user is then already at most $1/u$. The [statistical proof](../FrodoSecurity/Selector/StatRisk.lean) uses this fact in place of a distinguishing assumption. The [two numerical certificates](Correctness/README.md#lean-proof-for-frodo-640) and the expansion corrections yield the [combined Figure 5 bound](../FrodoSecurity/SECURITY-CLAIMS.md#public-key-selection-for-figure-5).

## Quantum costs

Let $q_D$ cap decapsulations, $\epsilon$ bound ciphertext point probabilities and $\tau$ bound expected peak salt multiplicity. Write $D_0=\delta_*+C_K+C_E$ and $a=2u e_{\rm sel}$. The [failure charge](../FrodoSecurity/SecurityProofs/Quantum/GHS5/FailurePrice.lean) satisfies [Price.selector_price](../FrodoSecurity/Selector/SelectorPrice.lean), which keeps the expansion corrections out of the DLWE coefficient.

$$
\Phi(x)=\left(2q_G\sqrt{2x}+2q_D(1+\sqrt\tau)\sqrt\epsilon\right)^2,
\qquad
\Phi(D_0+a\delta_*)\le\Phi(D_0)+a\Phi(\delta_*).
$$

Under the [shared-table hypotheses](#shared-ideal-expansion), the [selector](../FrodoSecurity/Selector/ForkGame.lean) runs once with key-tag cap $b_K=q_{\rm XOF}$. The monitor starts with challenge ciphertexts on tape. Each compressed hash call erases the old expansion and fills a new one. [Extraction](../FrodoSecurity/Selector/ForkCache.lean) reads the cache. Given at most $2q_{\rm XOF}$ direct lookups and $2q_G$ compressed reads across both traversals, a [complete pass or its inverse](../FrodoSecurity/Selector/OnePass.lean) costs at most $b=2(q_{\rm XOF}+2q_G)$ lookups.

Choose an integer $L>0$ with $L^2\ge4(q+q_D)$. The mean squared pass count $K$ equals one for a single pass or $(4L^2-1)/3$ for amplification. The [monitor's separate seed cost](../FrodoSecurity/SecurityProofs/GHSFrodo/SeedOracle.lean) before its reduction multiplier is

$$
\frac{\binom{u}{2}}{I}+\frac{\binom{N}{2}}{R}
+4Kb^2\max\{u/I,N/R\}.
$$

The source theorem also requires $R\ge4$, enough message–salt pairs for $N$ slots and an upper bound on each sampler point mass for the ciphertext-collision charge. These are ideal lookup counts. Running times, DLWE hardness at the simulated costs and security of a fixed SHAKE or AES implementation require separate analysis.
