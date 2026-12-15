# GHS25 in Lean

[**Full proof and numerical results**](GHS25-full-proof.pdf) · [Five-page comparison](GHS25.pdf) · [Published paper](https://doi.org/10.62056/a63zl83y6) · [Lean declarations](../FrodoSecurity/SecurityProofs/Claims/GHS.lean) · [Reproduce the results](#reproduce-the-results)

Lean verifies two multi-target reductions for the salted Fujisaki–Okamoto transform of Glabush, Hövelmanns and Stebila ([Figure 7](https://d1kjwivbowugqa.cloudfront.net/files/research/papers/CIC-GlaHovSte26.pdf#page=11)). Both reduce IND-CCA security of the key encapsulation mechanism (KEM) to IND-CPA security of the underlying public-key encryption scheme (PKE) with the same numbers of users and challenges.

For a public key $pk$, the sender samples a uniform message $m$ and salt $s$ independently. It encrypts $m$ with coins $G(pk,m,s)$ to obtain $c$, sends $(c,s)$ and derives the key $H(pk,m,c,s)$. The recipient decrypts and re-encrypts to check the ciphertext. The random oracles $G,H$ are independent.

- **Classical, implicit rejection.** If the check fails, the recipient substitutes a secret fallback message for $m$ in $H$.
- **Quantum, explicit rejection.** If the check fails, the recipient returns $\bot$. The adversary can query $G,H$ in superposition. Challenges and decapsulations are classical.

## What differs from the paper?

Let $N$ be the number of challenge slots and $S$ the size of the salt space. Write $q_G$ for the number of public queries to $G$. Let $P$ be the underlying encryption tester's advantage, measured throughout as absolute win bias $\lvert\Pr[\mathrm{win}]-1/2\rvert$. Each row in the comparison uses its own tester with the column's user and challenge counts. One hidden bit selects the left or right message in all challenges. Only $(1,1)$ is single-target.

| Published result | What Lean proves |
| --- | --- |
| [Theorem 5](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Theorem5.lean) · Quantum decapsulation | **Modified resources.** Lean recovers the printed disturbance term when $\binom{N}{2}\le S$. The per-user game adds half the public-key collision probability. The failure finder can use $q_G+N$ calls to $G$, compared with $q_G$ in print. A [direct failure bound](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Failure.lean) keeps $N$ out of the leading correctness term and bypasses Theorem 11. |
| [Theorem 6](../FrodoSecurity/SecurityProofs/Quantum/RewindTheorem.lean) · Quantum chosen-plaintext security | **Different inequality.** At query depth $d$ the printed encryption term is $4\sqrt{dP}$. With $D$ verified query groups, Lean gives $2DP$ for one pass or $4P$ with amplitude amplification. Both pay additional simulation losses. The [simulator](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Depth.lean) adds at most one layer per decapsulation. The [composition](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Composition.lean) uses a padded sequential schedule. Recovering the printed depth and running time remains open. |
| [Theorem 7](../FrodoSecurity/SecurityProofs/GHS/BoundedKeygen.lean) · Classical plaintext recovery | **Query counting matters.** Lean counts direct $G$ calls and plaintext checks together and charges for salt repetitions. Under a sufficient numerical condition it recovers the printed bound. Counting only direct calls admits a [checked counterexample](../FrodoSecurity/SecurityProofs/GHS/Theorem7Counterexample.lean) with success $3/4$ against a bound of $1/2$. |
| [Theorem 8](../FrodoSecurity/SecurityProofs/GHS/Printed.lean) · Classical decapsulation | **Printed inequality verified.** The solver may need more queries. Lean also proves a bound at the original cap. The printed proof overlooks [decapsulation of a future challenge](../FrodoSecurity/SecurityProofs/GHS/EarlierDecapsulation.lean). [Choosing the first accepted guess](../FrodoSecurity/SecurityProofs/GHS/SelectedError.lean) can favor decryption errors. A different solver establishes the inequality. |

The [comparison](GHS25.pdf) gives the full inequalities, conditions and single-target specializations. It uses the published numbering. The FrodoKEM paper cites the earlier classical results as Theorems 23 and 24, corresponding to published Theorems 7 and 8. Theorems 1 and 3 appear only as a benchmark. The direct failure bound applies to the constructed finder. Lean does not prove the general Theorem 11 here.

## End-to-end results

- **Classical.** The [direct reduction](../FrodoSecurity/SecurityProofs/GHS/BoundedComposition.lean) gives an encryption term of $2P$ instead of the $4P$ obtained by substituting Theorem 7 into Theorem 8. It detects the first overlap with a challenge address, even when a plaintext check rejects. This avoids charging for decryption errors across the whole batch.
- **Quantum.** The [composed bound](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Failure.lean) uses the same simulator in both steps. Amplification reuses all challenge ciphertexts and spends additional reversible computation. [Work.lean](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Work.lean) separates unit service costs from setup and local encryption.
- **FrodoPKE.** The [quantum reduction to learning with errors](GHS25-Frodo-LWE.pdf) covers Frodo-640, -976 and -1344. Key reuse saves a factor equal to the challenges per user on the public-key columns alone. The ciphertext-row cost remains linear in $N$. Both [profile theorems](../FrodoSecurity/SecurityProofs/GHSFrodo/Frodo.lean) assume independent uniform public matrices. The original seeded theorem takes a [one-pass query bound](../FrodoSecurity/SecurityProofs/GHSFrodo/SeedMonitor.lean) as input. The [counted monitor](../FrodoSecurity/Selector/Source.lean) derives it under explicit circuit assumptions.

These results concern GHS25. The [FrodoKEM Figure 5 proofs](../FrodoSecurity/SECURITY-CLAIMS.md) cover a different key derivation. The [fixed-ciphertext comparison](../FrodoSecurity/SecurityProofs/GHS/FinalHash.lean) does not establish equivalence of the two KEMs. The FrodoKEM implementation and parameters are unchanged.

## How the failure bound changes

For user $i$, let $p_i$ be the conditional probability that honest decryption fails after fixing that user's key. The message cancels in FrodoPKE. The [correctness proof](Correctness/GHS25-correctness.pdf) bounds $\delta(n_u)=\mathbb E[\max_i p_i]$. For a shared ideal expansion table the expectation also averages over the table. All seven comparisons now use the new bounds at $n_u=2^{32}$.

| Frodo profile | Previous upper bound | New upper bound | Lower bound on the same rate |
| --- | ---: | ---: | ---: |
| 640 | $2^{-106.7}$ | $2^{-118.032}$ | $2^{-118.091}$ |
| 976 | $2^{-167.6}$ | $2^{-175.928}$ | $2^{-175.980}$ |
| 1344 | $2^{-220.5}$ | $2^{-227.399}$ | $2^{-227.508}$ |

The [full proof](GHS25-full-proof.pdf) gives the generic transform comparison on pp. 1–5, the quantum reduction to LWE on pp. 6–8, the two-sided estimates on pp. 9–11 and the public selection argument on pp. 12–15. Page 16 derives both expansion query caps. Pages 17–18 put the terms together. The single-user columns retain the published failure bounds.

The [public selection proof](SELECTOR.md) bounds the error rate of a user identified by measuring a single public query. Its extra one-column LWE test pays for the entire simulated prefix. The final inequality takes the smaller of the worst-user cost and the selection cost including that LWE term.

Let $q_{\rm XOF}$ cap adversarial access to the tagged ideal expansion table. The selector can make at most $b_K=q_{\rm XOF}$ key-tag queries. The monitor uses at most $b=q_{\rm XOF}+2q_G$ queries to either tag per pass, forward or inverse. Its challenge ciphertexts are already on tape. A reversible cache supplies expanded entries to extraction.

**Verification status.** Lean checks the weighted search, Frodo change of measure, shared-table transfer, query bounds and symbolic CCA composition. The [source theorem](../FrodoSecurity/Selector/Source.lean) requires counted circuits that reproduce the selector and monitor outputs. The original profile reductions use the union bound. The [multi-user theorems](../FrodoSecurity/SecurityProofs/GHSFrodo/MultiUser.lean) also accept a direct bound on the expected maximum, without another factor of $n_u$. Sharper worst-user inputs and decimal evaluations use independent integer checks. The proof models ideal expansion and uniform public matrices.

## Reproduce the results

From the repository root, use [Lean 4.36.0](../BUILD.md) and Python 3.11 or later.

```sh
sh Lean/GHS25/check.sh --cache
python3 Lean/GHS25/comparison.py
python3 Lean/GHS25/example.py
```

The [full check](check.sh) builds the generic, FrodoPKE and selector theorems, audits transitive axioms, [replays the proof terms](Replay.lean) and runs the numerical tests. For the [selector check](check-selector.sh) alone, run `sh Lean/GHS25/check-selector.sh --cache`. Omit the cache flag if Mathlib is already built. See [audit coverage](../LEAN-AUDIT.md).

[comparison.py](comparison.py) reproduces page 1 for Frodo-640, Frodo-976 and Frodo-1344. Each group uses $(n_u,n_c)=(1,1),(1,2^{64}),(2^{32},2^{64})$. The adversary has a separate cap of $w=2^{64}$ calls to each of $G$, $H$ and decapsulation, in addition to $N=n_u n_c$ challenge slots. Use `--log2-w 40 48 64` to compare other budgets.

The table reports $-\log_2\ell$ for the additive loss before noise expansion. It leaves the PKE term and any public-key collision charge separate. A dash means $\ell\ge 1/2$. The estimates use the [Frodo parameter tables](https://d1kjwivbowugqa.cloudfront.net/files/research/papers/CIC-GLNPSV25.pdf) and the correctness and spread assumptions on page 1.

[example.py](example.py) reports all three profiles and both quantum modes. Its default is the improved worst-user bound with a shared ideal table, $w=2^{64}$ and $q_{\rm XOF}=w$, giving $b_K=w$ and $b=3w$. It reports the additive terms separately from the coefficients multiplying the LWE decision gaps. At other user counts the default falls back to the union bound. Use --log2-xof or --xof-queries to vary the expansion budget independently.

~~~sh
cd Lean/GHS25
python3 -B test_example.py
python3 -B example.py --method union
python3 -B example.py --method selector --fresh
python3 -B example.py --method selector
python3 -B example.py --method selector --xof-queries 79228162569604569814672605184
python3 -B example.py --profile 640 --log2-w 40 --method selector --log2-xof 40
~~~

The numerical tests include [Correctness/check.py](Correctness/check.py), the 63 entries on page 1 and the totals on pp. 17–18. They use Python's standard library. See the [calculation notes](Correctness/README.md) for the integer certificates.

Build each PDF from this directory with XeLaTeX, Latin Modern and IBM Plex Sans. Each entry point shares the relevant chapters with the full proof.

~~~sh
for src in GHS25-full-proof GHS25 GHS25-Frodo-LWE; do
  xelatex -no-shell-escape -halt-on-error "$src.tex"
  xelatex -no-shell-escape -halt-on-error "$src.tex"
done
(cd Correctness && xelatex -no-shell-escape -halt-on-error GHS25-correctness.tex &&
  xelatex -no-shell-escape -halt-on-error GHS25-correctness.tex)
~~~
