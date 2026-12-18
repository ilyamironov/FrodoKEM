# Section 5 with one shift

This guide covers the **computational** column of Table 3 in the
[paper](../FrodoKEM-CCA-CPA-theorems.pdf). Both conditional tail bounds use
one test, without the earlier frequency mixture. The statistical column is a
separate result.

## What the distinguisher does

[ShiftColumn.lean](../lean/ShiftColumn.lean) defines `OneShift.test` on one
ordinary normal-form DLWE challenge $(A,y)$ with $n$ samples and the original
Frodo secret and error law $\chi$. The test picks a target user and column,
plants the matrix before the simulation, and respects repeated matrix seeds.
It flips a fair coin and runs the selector once:

* On heads, insert $y+\Delta_1-A\Delta_2$ and accept a target hit. Draw the
  $2n$ coordinates of $\Delta$ independently from **$\nu$**.
* On tails, insert $y$ and accept a target miss, including abstention.

The shifted column has law $Q=(\chi*\nu)^{\otimes 2n}$, not the shift itself.
The uniform response remains uniform. With $p,p'$ the ordinary and shifted hit
probabilities, `coin_gap` proves that the absolute gap is $\varepsilon=|p'-p|/2$.
Thus $up'\le 1+2u\varepsilon$. The gap is taken **after** averaging over the
setup. A gap bound for the old frequency mixture alone does not imply a bound
for this test. No property of a fixed matrix generator or running-time bound
is being asserted.

## What Lean proves

For $P=\chi^{\otimes 2n}$ let $r(v)$ be the conditional failure rate of one
entry, $K(v)$ the target hit probability and $g(v)=c\prod_i w(v_i)$. Pay
$\eta=64u\,\mathbb E_P[(r-g)_+]$ for the excess, since $0\le K\le1$.
[ShiftMoment.lean](../lean/ShiftMoment.lean) applies weighted Hölder with
weight $uQ(v)K(v)$. Its mass is at most $1+2u\varepsilon$; dropping $K$ from
the moment leaves a product. For $\rho=\chi*\nu$ and $\alpha>1$, set

$$
J=\sum_{x:\chi(x)>0}\rho(x)\left(\frac{\chi(x)w(x)}{\rho(x)}\right)^\alpha,
\qquad d=64c\,(uJ^{2n})^{1/\alpha}.
$$

`selected_rate` gives the independent-noise bound. The public-table theorem
[`publicMessage_oneShift`](../lean/ShiftPublic.lean) adds the shared-table
correction $L_T$ outside the power and takes the minimum with the worst-user
bound:

$$
\mathrm{Adv}_{\mathrm{COR}}\le\min\{\delta(u),\ L_T+\eta+d(1+2u\varepsilon)^{1-1/\alpha}\}.
$$

* **Short proof.** `publicMessage_chernoff` needs no numerical certificate.
  [ShiftTail.lean](../lean/ShiftTail.lean) uses the two tails beginning at
  $a$ and $a+1$. Taking $w(x)=M_x=\mathbb E_{Y\sim\chi} z^{xY}$ and
  $c=(1+1/z)z^{-a}M_1$ makes $\eta=0$. The transfer uses a union bound.
* **Sharp proof.** Keep the overshoot instead of bounding it by a constant.
  [ShiftKernel.lean](../lean/ShiftKernel.lean) defines real averaging operators;
  `two_tail_eq` proves the identity. [ShiftDP.lean](../lean/ShiftDP.lean)
  proves that a finite, upward-rounded table controls the exact convolution
  for every qualifying vector, even beyond the last stored row. The extra
  factor of magnitude one is the independent additive error. [ShiftRare.lean](../lean/ShiftRare.lean)
  pays for vectors with too few coordinates of magnitudes 1, 2 or 3 via three
  binomial tails under the law proportional to $\chi(x)M_x$.
* **Concrete games.** [ShiftClassical.lean](../lean/ShiftClassical.lean) and
  [ShiftPublic.lean](../lean/ShiftPublic.lean) apply the result to the actual
  visit weights and to a public-table quantum strategy. [ShiftComparison.lean](../lean/ShiftComparison.lean)
  exports `classicalCCA_oneShift_bits`, `publicMessage_oneShift_bits`,
  `publicChooser_oneShift_bits` and `publicCCA_oneShift_bits`. The last one
  covers 976 and 1344. At the paper's full budgets the 640 quantum CCA bound
  is still vacuous, even though the 640 selector bound is useful.

## What remains numerical

For the sharp rows, Lean proves **soundness** and the final rounding, not the
execution of the large computation. The inputs are explicit propositions:

* [`Inputs`](../lean/ShiftCertificate.lean) requires `DP.Valid` and separate
  ceilings on the exceptional contribution and the one-dimensional moment
  coefficient. The finite table is independent of the selector.
* `SecondCheck` is needed for coherent access at 640. [ShiftWorst.lean](../lean/ShiftWorst.lean)
  bounds the fresh maximum by the excess plus an unshifted second moment.
  [ShiftTransfer.lean](../lean/ShiftTransfer.lean) proves the transfer ceilings;
  for 976 and 1344 the existing single-user bound and a union bound suffice.

The [checker](check.py) reads sampler weights and the [profile parameters](../lean/ShiftProfiles.lean)
from Lean source. It verifies the two exterior bounds and rounds the transition
probabilities upward with exact fractions. [envelope.cpp](envelope.cpp) builds
the seed path, then takes the maximum of upward-rounded integer dot products
at each sum of squares. It retains the last $b^2+1$ rows for support radius
$b$. The maximum over all offsets in the final $b^2$ rows bounds later exact
averages. The remaining scalar comparisons use 256-bit Arb intervals and fail
if inconclusive. This computation does **not** construct Lean proof terms.

Run from `Lean/MultiTarget` with Lean 4.36.0 and the sibling packages. The
second command also needs Python 3.10+, `python-flint` (tested with 0.9.0)
and a C++17 compiler. It builds in a temporary directory.

```sh
sh check.sh
python3 -B one_shift/check.py
```

At $u=2^{32}$, $b_{\rm key}\le 2^{96}+3\cdot 2^{64}$ and an assumed
$\varepsilon\le 2^{-33}$ for the new induced test, the checker gives the
following values. Peak and stopping maximum are in units of $2^{-31}$.
The last two columns are exponents $x$ for a failure upper bound $2^{-x}$,
not security levels. The checker uses the conservative transfer ceiling and
rounds the exponents shown here down.

| Profile | Peak | Stopping maximum | Checked exponent | Paper target |
| ---: | ---: | ---: | ---: | ---: |
| 640 | 129099522 | 123198179 | 137.369 | 137.35 |
| 976 | 106716092 | 102805453 | 198.288 | 198.27 |
| 1344 | 94482385 | 86161730 | 250.146 | 250.14 |
