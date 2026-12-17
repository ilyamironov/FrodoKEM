# Classical FrodoKEM-640 with a Gaussian DLWE assumption

[The main theorem](Selector/GaussianUniform.lean) is **cca_gaussian640_ideal** in
**Frodo.Security.Figure5Matching**. It covers standard Figure 5 with implicit
rejection and shared ideal noise expansion.

Take $u=2^{32}$ users, at most $c=2^{64}$ challenges per user and $w=2^{64}$.
Public $G_2$ calls, public $F$ calls and decapsulations each have cap $w$.
The tagged expansion program can read up to $uc+3w$ entries. Challenges
are accounted for separately. $G_1$ hashes public keys. The theorem
does not require a $G_1$ call cap. It requires a legal adversary and
the counted public program in [FigureSelection](Selector/FigureSelection.lean).

Write $\mathrm{Adv}_{\rm CCA}$ and $P$ for $2|\Pr[\mathrm{win}]-1/2|$ in
the KEM game and in the **multi-target FrodoPKE IND-CPA** game, respectively.
The reduction supplies one legal CPA test with the same $u,c$ and a common
hidden bit. Let $R$ be the [residual overlap probability](SECURITY-CLAIMS.md#one-cpa-test-bounds-the-residual-and-the-full-game).
Both quantities satisfy

$$
\max\{R,\mathrm{Adv}_{\rm CCA}\}<P+L.
$$

## What the numbers assume

Let $T$ bound the full cost of **each induced decision test**, including
simulation. Each test receives **one** uniform matrix $A$ and one column
$y$. The real branch samples $y=As+e\bmod 32768$ with 640 independent
entries each in $s,e$, drawn by rounding a centered normal of standard
deviation 2.8. The other branch uses an independent uniform column.
The gap is the absolute difference in acceptance probabilities.

The checked implication assumes gap at most $T/2^{149.8}$ for each of
ten specified tests, one per active frequency. The number 149.8 motivates
a hypothesis about time and advantage. Lean proves neither this hypothesis
nor a circuit bound $T$ from the oracle caps. The test sets and the
inequalities are explicit in the theorem.

| Per-test budget | Upper bound on $L$ |
|---|---|
| $0\le T\le 2^{128.8}$ | $0.873\cdot 2^{-61}$ |
| $2^{128.8}<T\le 2^{129}$ | $0.938\cdot 2^{-61}$ |

These are additive reduction losses. A concrete security estimate also
needs the cost and advantage of the resulting CPA test.

## What changed in the duplicate-key argument

Equal public matrix seeds need not give equal serialized keys. Equality also
forces equality of $B=AS+E$. For a pair of users the key-noise labels agree
with probability $2^{-256}$. Conditional on distinct labels, the ideal
expansion supplies independent buffers. Fix both matrix seeds, both secret
matrices and the first error matrix. Equality determines all 5,120 residues
of the second error matrix. Each has mass at most $1/4$. Hence

$$
\Pr[\text{duplicate public key}]
 \le {u\choose 2}(2^{-256}+2^{-10240})<2^{-193}.
$$

[DuplicateAtom](Selector/DuplicateAtom.lean) reuses the checked block
point-mass proof after transposition. [DuplicateKeys](Selector/DuplicateKeys.lean)
averages over the shared expansion table and [DuplicateJoint](Selector/DuplicateJoint.lean)
composes the bound with the CCA game. The independent digest-collision
charge remains. The leading constant in units of $2^{-65}$ drops from 9 to 7.

For a fixed public matrix generator, [cca_column640_tight](Selector/DuplicateColumn.lean)
also retains the original one-test result with the actual Frodo word law.
If $e_{\rm col}$ is the absolute gap of that seeded test, the loss is at most

$$
\min\{2^{-49},\
7\cdot2^{-65}+2^{-126}+2^{-74.352}+2^{-41.352} e_{\rm col}\}.
$$

In particular $e_{\rm col}\le 2^{-32}$ suffices for $L\le 2^{-62.19}$.
This uses a different hardness assumption from the uniform Gaussian test.

## Why changing one column suffices

1. Choose a public query slot. Its address assigns weight to the selected
   user. Plant one key column of a random user and generate the remaining
   columns, including the other seven of that key, with the Frodo sampler.
   Without a shift, the probability of selecting the planted user is at
   most $1/u$. The [frequency certificate](Selector/GaussianProfile.lean)
   requires bounds on the shifted probabilities.
2. A Gaussian has unbounded support. A direct reverse likelihood ratio
   against the bounded Frodo law is therefore infinite. The
   [public test](Selector/GaussianTest.lean) tosses a fair coin and either
   runs the selector after a random translation of the response or returns
   its complement on the original response. The translation mixes the
   five-point smoothing distribution with signed single-coordinate shifts.
   The [tail comparison](Selector/GaussianBins.lean) covers every integer
   outside the Frodo support. A uniform response is translation invariant,
   so its acceptance probability is exactly $1/2$.
3. The [product proof](Selector/GaussianProduct.lean) and the
   [order-2048 comparison](Selector/GaussianSwitch.lean) bound a rare
   selection event on 1,280 coordinates. Let $\epsilon$ bound the absolute
   gap of each test. For the 13-unit translation profile the multiplier is

$$
H=\left[2^{32}\,1.06^{1280}
\left(\frac{1.72+2^{33}\epsilon}{0.94}\right)^{2047}\right]^{1/2048}.
$$

[GaussianWeight](Selector/GaussianWeight.lean) includes both shared-table
corrections and gives a total correctness charge at most $H\,2^{-74.352}$.
[GaussianCCA](Selector/GaussianCCA.lean) gives
$L=7\cdot2^{-65}+2^{-126}+H\,2^{-74.352}$.
For the 11-unit translation, replace $1.72$ and $0.94$ by $1$ and $0.865$.
[cca_gaussian640_best](Selector/GaussianUniform.lean) takes the smaller
of the two multipliers when the ten tests for **each** choice satisfy
their bounds. The two gap bounds can differ. Both choices give the same
CPA test, so taking the smaller loss incurs no further factor. The
numerical bounds above use only the ten tests for the 13-unit choice.

## Matrix model and simulation

The uniform-matrix theorem uses a programmable ideal table indexed by the
16-byte matrix seed. [GaussianIdeal](Selector/GaussianIdeal.lean) plants
the challenge matrix at one random seed, preserving repeated reads.
The gap is taken after averaging the setup. [GaussianNormal](Selector/GaussianNormal.lean)
proves the exact change of convention from $(e,-s)$ to $(e,s)$.
[GaussianGenerator](Selector/GaussianGenerator.lean) realizes arbitrary
decoded tables through the byte-level generator interface. It makes no
claim about a fixed AES permutation or SHAKE.

The separate **cca_gaussian640_uniform** accepts the larger, explicitly
defined **adjustedGap**. [GaussianPrice](Selector/GaussianPrice.lean)
bounds the numerical slack. [DuplicateCache](Selector/DuplicateCache.lean)
bounds ambiguity of cached encryption inputs and the transfer loss when
the two experiments agree off that event. Implementing an efficient cache
and proving its agreement and cost are separate obligations. The ideal
theorem above takes the gap directly on its stated test.

## Reproduce

From the FrodoSecurity directory with the pinned Lean 4.36 toolchain, run

    lake build Selector.GaussianUniform Selector.DuplicateColumn Selector.DuplicateCache
    sh ../check.sh --selector-only

The [quantum proof](../DEPTH-SENSITIVE-CCA.md) uses its own correctness
bound. The classical Gaussian switch does not automatically extend to a
coherent oracle.
