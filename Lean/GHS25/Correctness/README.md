# FrodoPKE correctness certificates

Run both checks from the repository root with Python 3.11 or later. Both use the standard library.

```sh
python3 -B Lean/GHS25/Correctness/check.py
python3 -B Lean/GHS25/check_tables.py
```

[check.py](check.py) recomputes the integer certificates and checks the seven comparison rows without public selection. [check_tables.py](../check_tables.py) checks all 99 entries of the [page 1 source](../Transform.tex), including the four selection rows. It reads the certified endpoints and also reports examples with shared expansion. The [separate PDF check](../README.md#reproduce-the-results) compares the rendered table and chart.

## Worst-user error

For $u=2^{32}$ users, let $p_i$ be the probability of decryption failure given user $i$'s key pair. The message cancels in FrodoPKE. The parameter in [FrodoKEM, Definition 8](https://doi.org/10.62056/ayivom2hd) is $\delta(u)=\mathbb E[\max_i p_i]$. All columns below are negative base-two logarithms. The left endpoint of each interval gives an **upper** bound on failure.

| Profile | Single-user bound | Union bound | Interval for $-\log_2\delta(u)$ |
|---|---:|---:|---:|
| Frodo-640 | 138.7 | 106.7 | [118.032, 118.091] |
| Frodo-976 | 199.6 | 167.6 | [175.928, 175.980] |
| Frodo-1344 | 252.5 | 220.5 | [227.399, 227.508] |

[correctness.py](correctness.py) uses the Table 3 coefficient counts, rounds the upper estimate outward and adds the empirical encryption correction. [lower.py](lower.py) retains one column at a strict maximum and accounts for possible key-seed repetitions. Both verify fractional exponents by integer comparisons.

The intervals hold for independent sampler words and in expectation over an ideal table with independent key and encryption tags. The latter calculation uses at least $2^{128}$ possible key seeds and $2^{2k}$ encryption seeds, where the message length $k$ is 128, 192 or 256 bits in profile order. The [Lean multi-user reductions](../../FrodoSecurity/SecurityProofs/GHSFrodo/MultiUser.lean) accept the upper bound as an input. The numerical enclosures are checked separately in Python.

## Public selection

The [Lean proof for Frodo-640](#lean-proof-for-frodo-640) below independently verifies the first entry of the fresh row and its use in standard FrodoKEM.

The [selector proof](../SELECTOR.md) bounds a different quantity, the failure rate of a user selected using public information. Write $\delta_*$ for the fresh coefficient, $C_K,C_E$ for the two ideal-table corrections and $e_{\rm sel}$ for the additional one-column decisional learning with errors (DLWE) acceptance gap. With fresh words both corrections vanish. The table gives exponents $x$ such that $D_0=\delta_*+C_K+C_E\le 2^{-x}$. The full bound adds $2u e_{\rm sel}\delta_*$ to $D_0$.

For the shared table use $2^{2k}$ labels per tag, $N=2^{96}$ challenge slots and a cap of $w=2^{64}$ calls to each public hash. The expansion cap $q_{\rm XOF}$ counts adversarial full-tape lookups separately.

| Model | Frodo-640 | Frodo-976 | Frodo-1344 |
|---|---:|---:|---:|
| Fresh words | 138.352 | 199.276 | 251.141 |
| Classical implicit rejection, either cap below | 138.352 | 199.276 | 251.141 |
| Coherent, $q_{\rm XOF}=w$ | 138.352 | 199.276 | 251.141 |
| Coherent, $q_{\rm XOF}=N+3w$ | 138.350 | 199.276 | 251.141 |

[selector.py](selector.py) adds each correction to the unrounded coefficient and rounds upward on a common integer scale. Equal displayed exponents can therefore hide different corrections. Page 6 assumes $e_{\rm sel}\le 2^{-33}$ for fresh words, which costs one bit at this user count. Page 1 leaves the gaps symbolic. The [classical explicit-rejection proof](../SELECTOR.md#classical-explicit-rejection) uses the fresh coefficient twice, with separate gaps for the public log and the passive test. The selector exponents alone do not bound the full CCA advantage.

## Lean proof for Frodo-640

With $u=2^{32}$, [frequency640_le](../../FrodoSecurity/Selector/CertSampler.lean) proves $\delta_*\le 2^{-138.352}$ for the IETF noise law. The same result covers both matrix generators. [delta_margin](../../FrodoSecurity/Selector/CertProof.lean) reserves $2^{-162}$ inside this bound for the [classical shared-table corrections](../../FrodoSecurity/Selector/CertPrice.lean). The following calculation is independent of the Python checker.

1. **Sampler.** A uniform 16-bit word gives [25 signed outcomes](../../FrodoSecurity/Selector/CertSupport.lean) from $-12$ to $12$. The two sign choices at zero are combined. The proof identifies their exact masses modulo $2^{15}$ and verifies that the centered lift is odd on the support.
2. **Fourier magnitudes.** Use tilt $z=1.045811$ and a grid of 2,048 roots of unity. [Squaring each magnitude](../../FrodoSecurity/Selector/CertMagnitude.lean) gives a double sum over two sampler outputs. [Grouping by their absolute difference](../../FrodoSecurity/Selector/CertLag.lean) leaves 25 nonnegative rational weights multiplying cosines. [Half-angle identities](../../FrodoSecurity/Selector/CertCos.lean) enclose the cosines. [The rounding proof](../../FrodoSecurity/Selector/CertSquare.lean) allows for either sign of the cosine.
3. **Low frequencies.** Let $d=\min(j,2048-j)$ be the distance of a frequency $j$ from zero. For $d<10$, use the [five-point shift](../../FrodoSecurity/Selector/CertMomentData.lean) supported on $0,\pm1,\pm2$. The [moment proof](../../FrodoSecurity/Selector/CertMoment.lean) verifies a Hölder bound of order 433 for each of ten distinct distances. The two signs of a frequency share the same bound.
4. **Remaining frequencies.** For $d\ge10$ the [direct average](../../FrodoSecurity/Selector/CertChecks.lean) of the coordinate magnitudes is at most $1.036$. For $d\ge64$ one only needs the frequency-dependent bound at multiplier one. At other multipliers the frequency-zero upper bound suffices. This reduces the number of integer checks.
5. **Sum.** The [aggregate proof](../../FrodoSecurity/Selector/CertAggregate.lean) combines 1,280 coordinates per column and 64 decoded cells. It clears denominators and checks the fractional exponent using $0.352=44/125$. Lean generates integer tables at elaboration and checks their defining inequalities by kernel reduction.

**Second moment without DLWE.** The [unshifted certificate](../../FrodoSecurity/Selector/StatMoment.lean) keeps the same grid, tilt and pointwise bounds. For the 19 inner frequencies it checks ten distinct upper bounds on the root mean square of the magnitude under the IETF sampler. For a selection weight $K$ on an embedded column, $0\le K\le 1$ and $\mathbb E K\le 1/u$. For each nonnegative product of coordinate bounds $H$, Cauchy–Schwarz gives
$$
u\,\mathbb E[KH]\le u\sqrt{\mathbb E[K^2]\,\mathbb E[H^2]}
\le \sqrt{u}\sqrt{\mathbb E[H^2]}.
$$
The [sum over all frequencies](../../FrodoSecurity/Selector/StatProof.lean) bounds the fresh selected rate by $(99/100)2^{-113}$. This argument makes no assumption about distinguishing public keys. The [classical Figure 5 application](../../FrodoSecurity/SECURITY-CLAIMS.md#public-key-selection-for-figure-5) takes the smaller of the statistical and computational bounds.

From the repository root run `sh Lean/check.sh --selector-only` to audit the axioms and replay the selector modules. The other profiles and the statistical worst-user intervals above still use the separate Python calculations.
