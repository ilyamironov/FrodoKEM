# Worst-user correctness for FrodoPKE

[Read the nine-page note](GHS25-correctness.pdf) or [edit its source](GHS25-correctness.tex). The same proof is part of the [full comparison](../GHS25-full-proof.pdf), where the final two pages substitute these estimates into the CCA bound.

## Result

The parameter in [FrodoKEM, Definition 8](https://doi.org/10.62056/ayivom2hd) is the expected maximum over users of the conditional error probability. For FrodoPKE the failure event is independent of the message. With $u=2^{32}$ the following intervals enclose $-\log_2\delta(u)$.

| Parameters | Previous lower bound | New interval |
|---|---:|---:|
| Frodo-640 | 106.7 | [118.032, 118.091] |
| Frodo-976 | 167.6 | [175.928, 175.980] |
| Frodo-1344 | 220.5 | [227.399, 227.508] |

The proof uses independent Table 3 coefficients. The same endpoints hold in expectation over an ideal expansion table with independent key and encryption tags, independent uniform key labels from a set of at least $2^{128}$ seeds, and $2^{256}$, $2^{384}$ or $2^{512}$ encryption seeds respectively. No assertion about a fixed implementation of SHAKE follows. The intervals bound a correctness parameter. They do not provide a lower bound on an adversary's advantage.

Page 1 preserves the comparison's three target counts per profile. It uses the left endpoints for the many-user columns. Its spread assumption and separate noise-expansion and collision terms have the same scope as before. The page 1 table excludes the additional public selection argument on pages 5–8.

## Reproduce

Run from this directory using Python 3.11 or later. No third-party modules are required.

~~~sh
python3 -B check.py
~~~

The checks recompute all endpoints from the coefficient counts, verify the stated inequalities by integer comparisons and compare the 63 table cells with regression values. To isolate a step, run a script directly.

- [correctness.py](correctness.py) computes the upper bound on the expected maximum. It includes the ideal-table correction in the last inequality.
- [lower.py](lower.py) computes a lower bound by retaining a single column at a strict maximum. It verifies the lower bound after allowing for key-seed collisions.
- [selector.py](selector.py) bounds the numerical coefficient in the separate public selection argument. It leaves the LWE distinguishing gap symbolic. The base calculation uses independently sampled key tapes and independent uniform public matrices. The shared-table calculation adds the cost of repeated key labels, coherent access to hidden key labels and sampling error in the empirical encryption rate. It checks both caps in the table below.
- [comparison.py](comparison.py) evaluates the printed and verified formulas with the new input. It reads the claimed endpoints so it is fast to rerun. Run check.py to recompute their certificates. The keyword improved=False in losses restores the union bound. Other query caps are available through --log2-w.

## Public selection in the quantum proof

Write $u=2^{32}$ for the number of users. Let $e_{\rm sel}$ bound the absolute differences in acceptance probability of the two one-column LWE tests across all frequencies. If the table entry below is $a$, the expected error of the selected user is at most $(1+2u e_{\rm sel})2^{-a}$. The selection rate has a different meaning from the expected maximum above.

| Model and selector cap | 640 | 976 | 1344 |
| --- | ---: | ---: | ---: |
| Fresh words | 138.352 | 199.276 | 251.141 |
| Ideal table, $b_K\le 2^{64}$ | 138.352 | 199.276 | 251.141 |
| Ideal table, $b_K\le 2^{96}+3\cdot 2^{64}$ | 138.350 | 199.276 | 251.141 |

The last two rows use independent key and encryption tags with $2^{2k}$ entries each, for message lengths $k=128,192,256$. Count every selector query that can touch the key tag, including preparation and mixed-tag queries. These are conditional examples. The [counted circuit proof](../SELECTOR.md) gives $b_K=q_{\rm XOF}$ and $b=q_{\rm XOF}+2q_G$. The latter also enters the worst-user CCA bound.

## Building the note

For the note run XeLaTeX twice with Latin Modern and IBM Plex Sans installed.

~~~sh
xelatex -no-shell-escape -halt-on-error GHS25-correctness.tex
xelatex -no-shell-escape -halt-on-error GHS25-correctness.tex
~~~

## Proof status

The existing [screened quantum reduction](https://github.com/ilyamironov/FrodoKEM/blob/ghs25/Lean/FrodoSecurity/SecurityProofs/Quantum/GHS5/Failure.lean) already takes a bound on the expected maximum. The [Frodo specialization](https://github.com/ilyamironov/FrodoKEM/blob/ghs25/Lean/FrodoSecurity/SecurityProofs/GHSFrodo/Main.lean) passes the union bound. The [multi-user theorems](../../FrodoSecurity/SecurityProofs/GHSFrodo/MultiUser.lean) can instead use an external upper bound on the expected maximum. The [single-key result](https://github.com/ilyamironov/FrodoKEM/blob/ghs25/Lean/FrodoSecurity/SecurityProofs/GHSFrodo/ProfileFailure.lean) supplies the input for the ideal-table variance correction. The [selector modules](../SELECTOR.md) verify the symbolic refinement, including the shared ideal table, under explicit circuit and probability-law hypotheses. The numerical certificates and sharper worst-user bounds are checked separately in Python.

For comparison, [GHS25](https://doi.org/10.62056/a63zl83y6) gives the failure-finding reduction in Theorem 5. Pages 5–8 of this note modify its analysis for the public reference process used in the screened reduction. The LWE test must pay for the full simulated prefix, including state preparation and the extraction procedure. Its cost cannot be inferred from the public oracle caps alone.
