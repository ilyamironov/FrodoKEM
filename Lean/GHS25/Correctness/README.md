# FrodoPKE correctness certificates

Run both checks from the repository root with Python 3.11 or later. Both use the standard library.

```sh
python3 -B Lean/GHS25/Correctness/check.py
python3 -B Lean/GHS25/check_tables.py
```

[check.py](check.py) recomputes the integer certificates and checks the seven comparison rows without public selection. [check_tables.py](../check_tables.py) checks all 99 entries on page 1 of [GHS25.pdf](../GHS25.pdf), including the four selection rows. It reads the certified endpoints and also reports examples with shared expansion.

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

The [selector proof](../SELECTOR.md) bounds a different quantity, the failure rate of a user selected using public information. Write $\delta_*$ for the fresh coefficient, $C_K,C_E$ for the two ideal-table corrections and $e_{\rm sel}$ for the additional one-column decisional learning with errors (DLWE) acceptance gap. With fresh words both corrections vanish. The table gives exponents $x$ such that $D_0=\delta_*+C_K+C_E\le 2^{-x}$. The full bound adds $2u e_{\rm sel}\delta_*$ to $D_0$.

For the shared table use $2^{2k}$ labels per tag, $N=2^{96}$ challenge slots and a cap of $w=2^{64}$ calls to each public hash. The expansion cap $q_{\rm XOF}$ counts adversarial full-tape lookups separately.

| Model | Frodo-640 | Frodo-976 | Frodo-1344 |
|---|---:|---:|---:|
| Fresh words | 138.352 | 199.276 | 251.141 |
| Classical implicit rejection, either cap below | 138.352 | 199.276 | 251.141 |
| Coherent, $q_{\rm XOF}=w$ | 138.352 | 199.276 | 251.141 |
| Coherent, $q_{\rm XOF}=N+3w$ | 138.350 | 199.276 | 251.141 |

[selector.py](selector.py) adds each correction to the unrounded coefficient and rounds upward on a common integer scale. Equal displayed exponents can therefore hide different corrections. Page 6 assumes $e_{\rm sel}\le 2^{-33}$ for fresh words, which costs one bit at this user count. Page 1 leaves the gaps symbolic. The [classical explicit-rejection proof](../SELECTOR.md#classical-explicit-rejection) uses the fresh coefficient twice, with separate gaps for the public log and the passive test. The selector exponents alone do not bound the full CCA advantage.
