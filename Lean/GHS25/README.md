# GHS25 on FrodoPKE

[**Seven-page summary**](GHS25.pdf) · [Published paper](https://doi.org/10.62056/a63zl83y6) · [Selector assumptions](SELECTOR.md) · [Numerical certificates](Correctness/README.md) · [Audit](../LEAN-AUDIT.md)

The development studies the salted Fujisaki–Okamoto transform of Glabush, Hövelmanns and Stebila (GHS25, Figure 7). It bounds chosen-ciphertext security of the key encapsulation mechanism (KEM) using chosen-plaintext security of the underlying public-key encryption scheme (PKE). The [FrodoKEM Figure 5 results](../FrodoSecurity/SECURITY-CLAIMS.md) cover a different key derivation. An equivalence of the two KEMs has not been established.

For a public key $pk$, the sender samples a message $m$ and salt $s$ independently and uniformly. It encrypts $m$ using coins $G(pk,m,s)$, sends the ciphertext and salt $(c,s)$, and derives the key $H(pk,m,c,s)$. The random oracles $G$ and $H$ are independent. On a failed re-encryption check, classical implicit rejection uses a secret fallback message in $H$. Explicit rejection returns $\bot$ in both the classical and quantum games. Quantum hash queries may be in superposition. Challenges and decapsulations stay classical.

## Printed and verified bounds

With $n_u$ users and $n_c$ challenges per user, there are $N=n_u n_c$ challenge slots. Let $P$ bound the **multi-target PKE** win bias $|\Pr[\mathrm{win}]-1/2|$ for the tests in a given row of the summary. One hidden bit governs every slot. Only $(1,1)$ is single-target. Each test must be priced at its own running time, including the simulation.

**Reading page 1.** A cell $x$ means an additive loss of approximately $2^{-x}$ in absolute win bias. The [display function](Correctness/comparison.py) rounds the exponent to the nearest hundredth. A dash means the additive term alone reaches $1/2$. For a complete bound, include the row's PKE term, any selection charge and the indicated collision term. For example, the Frodo-976 one-pass row at $(2^{32},2^{64})$ gives approximately $2^{-44.93}$ before adding $4rP$ and half the public-key collision probability, with $r=3\cdot 2^{64}$. This is a comparison of reduction losses. It supplies no concrete running-time bound for the PKE test.

The [FrodoKEM comparison](../MultiTarget/README.md) uses twice the absolute win bias, whose maximum is $1$. Doubling a loss subtracts one from its exponent. The games also use different key derivations, rejection rules and oracle budgets, so converting units alone does not make their rows interchangeable.

| GHS25 result | What Lean establishes |
| --- | --- |
| [Theorem 5](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Theorem5.lean) · Quantum decapsulation | The printed disturbance term holds when the number of salts is at least $\binom{N}{2}$. The per-user bound charges half the public-key collision probability. The finder can use $N$ additional calls to $G$. A [direct failure estimate](../FrodoSecurity/SecurityProofs/Quantum/GHS5/Failure.lean) avoids applying Theorem 11 to this finder. |
| [Theorem 6](../FrodoSecurity/SecurityProofs/Quantum/RewindTheorem.lean) · Quantum encryption | For printed depth $d$, the paper charges $4\sqrt{dP}$. With $D$ simulated query groups, Lean gives $2DP$ for one pass or $4P$ with amplification, plus simulation losses. Matching the printed depth and running time remains open. |
| [Theorem 7](../FrodoSecurity/SecurityProofs/GHS/BoundedKeygen.lean) · Plaintext recovery | Count plaintext checks together with public $G$ calls and allow for repeated salts. The printed bound follows under a sufficient numerical condition. A [checked example](../FrodoSecurity/SecurityProofs/GHS/Theorem7Counterexample.lean) shows why the checks matter. |
| [Theorem 8](../FrodoSecurity/SecurityProofs/GHS/Printed.lean) · Classical decapsulation | An [earlier decapsulation](../FrodoSecurity/SecurityProofs/GHS/EarlierDecapsulation.lean) can match a future challenge. The [first accepted guess](../FrodoSecurity/SecurityProofs/GHS/SelectedError.lean) can favor decryption errors. The revised statement names a solver whose list of checks can be exponential. A separate bound retains the original query cap at a possible loss in bias. |

Theorems 1 and 3 serve as comparisons. This development does not prove the general Theorem 11. Pages 2–5 give the inequalities and query budgets. The “Printed” rows evaluate the paper’s formulas at the stated caps. A repaired solver can exceed those caps.

## Which classical tests does the bound use?

An earlier Lean statement of Theorem 8 allowed **any** solver. Suppose the message space has size $M$ and the single-key worst-message error is $\delta(1)$. The [list solver](../FrodoSecurity/SecurityProofs/GHS/GuessSolver.lean) can ignore the attack, check $M-1$ messages against a challenge and guess the remaining one on a miss. Its recovery probability is at least $1-\delta(1)$. Adding the worst-user error already gives at least one. The old existential inequality was therefore vacuous.

The revised statements specify the following algorithms. When a theorem leaves a Boolean choice, take $P$ to cover all listed branches. The proof does not need a procedure for finding the best one.

| Result | Construction in the statement |
| --- | --- |
| Theorem 7 | [`countedTest`](../FrodoSecurity/SecurityProofs/GHS/BoundedKeygen.lean) tests recovery or overlap after checking for duplicate keys. [`rowTest`](../FrodoSecurity/SecurityProofs/GHS/Theorem7.lean) and [`test`](../FrodoSecurity/SecurityProofs/GHS/PointBound.lean) specify the corresponding tests for the other oracle representations. |
| Theorem 7, variants | [`public_witness`](../FrodoSecurity/SecurityProofs/GHS/PointReduction.lean) fixes the two branches of `publicTest`. [`userTest`](../FrodoSecurity/SecurityProofs/GHS/PerUser.lean) also permits either stopping or retrying on duplicate keys. |
| Theorem 8, printed inequality | [`printedSolver`](../FrodoSecurity/SecurityProofs/GHS/Printed.lean) uses an extractor with bounded retries for duplicate keys and a [fixed message list](../FrodoSecurity/SecurityProofs/GHS/PaperBudget.lean). It chooses between them by a fair coin, or uses just the list if it covers at least half the messages. Page 5 gives the check budget. |
| Lean direct | [`direct_to_indCPA`](../FrodoSecurity/SecurityProofs/GHS/BoundedComposition.lean) applies `countedTest` to `Extract.solver` on the input attack. It bypasses the list. Preprocessing uses at most $n_u-1$ additional key generations and $n_u(n_u-1)$ comparisons. |
| Event + select and Explicit + select | [`selectorTest`](../FrodoSecurity/Selector/ClassicalDirect.lean) uses only the overlap branch. It runs on the given attack for implicit rejection and the compiled passive attack for explicit rejection. |
| Separate reduction to single-user PKE | [`GHS.indCCA_to_indCPA`](../FrodoSecurity/SecurityProofs/GHS/Classical.lean) names four tests, `recoveryTest` and `overlapTest` for each of the designated-user and cross-user solvers. |

**Cost remains a condition.** Lean’s `Within` counts specified queries. Local computation is unbounded, so even a zero-query adversary could search for secret keys. Naming the tests fixes which biases enter the inequalities. Applying a computational hardness assumption still requires an implementation and a cost bound for those tests, including setup, local simulation and any ideal tables.

## Classical explicit rejection

The “Explicit + select” row on page 1 and the formula on page 4 cover failed decapsulation returning $\bot$. The [game](../FrodoSecurity/Selector/ExplicitExperiment.lean) uses the existing classical query interface. A [legal attack](../FrodoSecurity/Selector/ExplicitTotal.lean) returns a guess on every path and requests at most $n_c$ challenges per user. A previous challenge is refused only for its issuing user. Refusal and rejection both return the same failure symbol.

Let $q_G,q_H,q_D$ cap calls to $G,H$ and decapsulation. The [simulator](../FrodoSecurity/Selector/ExplicitCompiler.lean) logs public $G$ answers. On an allowed query it returns the key for the first matching encryption under the supplied public key and salt, or $\bot$ on a miss. It makes at most $q_G$ calls to $G$, $q_H+q_D$ to $H$ and zero external decapsulations. The Lean implementation searches a list, so the running time of the PKE test must include this work.

Let $\varepsilon$ bound the probability of any particular ciphertext for a fixed public key and message over fresh coins. Let $\kappa$ be the probability of duplicate public keys. Write $\delta_G$ for the decryption error of the user selected by a uniformly chosen public $G$ slot on the simulated path. The [comparison](../FrodoSecurity/Selector/ExplicitCCA.lean) gives

$$
I_{\rm explicit}(A)\le I_{\rm passive}(B)+q_G\delta_G+q_D\varepsilon+\kappa .
$$

For distinct keys, an entry first used by a challenge can match only that user's forbidden ciphertext. A legal, valid miss must therefore guess an unseen entry. The [proof](../FrodoSecurity/Selector/ExplicitCoupling.lean) charges this event at the time of the miss and continues on the simulated answer. This also covers a decapsulation that will match a future challenge. The comparison has no correctness term proportional to $N$.

The [composition with IND-CPA](../FrodoSecurity/Selector/ExplicitCCA.lean) uses one multi-target PKE test. It retains the passive reduction's separate correctness and collision charges. The [fresh FrodoPKE bound](../FrodoSecurity/Selector/ExplicitFrodo.lean) prices both public selectors with their own one-column tests. See [the two selector rates](SELECTOR.md#classical-explicit-rejection) for the assumptions. The extension covers fresh sampler words and classical decapsulation queries.

## What improves for multiple targets?

- **Classical.** Composing Theorems 7 and 8 costs $4P$. A [direct reduction](../FrodoSecurity/SecurityProofs/GHS/BoundedComposition.lean) costs $2P$. A [single test](../FrodoSecurity/Selector/ClassicalCCA.lean) reports whether a challenge address overlaps a public query, plaintext check or another challenge. This costs $P$ plus an explicit public-key collision charge.
- **Correctness.** Each public query selects a user before fresh encryption coins are drawn. Weighting each user's failure rate by that selection probability can improve on the expected worst user. The [one-key theorem](../FrodoSecurity/Selector/PublicFailure.lean) reduces this step to additional decisional learning with errors (DLWE) tests. The numerical table leaves their advantage symbolic.
- **Quantum.** A [reversible monitor](../FrodoSecurity/Selector/OnePass.lean) runs the simulation forward and backward. Amplification reuses the challenge ciphertexts at additional computational cost. For [FrodoPKE](../FrodoSecurity/SecurityProofs/GHSFrodo/Frodo.lean), the DLWE reduction pays for public-key columns once per user and for ciphertext rows once per challenge.

Page 1 uses independent uniform public matrices and fresh sampler words. The cap $2^{64}$ applies separately to each hash and to decapsulation. The entries measure additive losses before the PKE term and stated extra charges. Python evaluates the table and chart. Lean also certifies the [fresh Frodo-640 coefficient](Correctness/README.md#lean-proof-for-frodo-640). The other selector coefficients and worst-user intervals rely on the numerical calculations. The chart assumes a $2^{-33}$ gap for illustration. Lean leaves that hardness assumption open.

The [shared expansion analysis](SELECTOR.md#shared-ideal-expansion) has a separate lookup budget. Its quantum bound assumes the selector and monitor admit specified bounded implementations. The repository proves implications between the hypotheses but supplies no such instance for the full simulation. The classical counted result constructs its selector from a single attack program with a lookup cap across tables. Neither analysis proves security for fixed SHAKE or AES.

## Reproduce the results

From the repository root with Lean 4.36.0 and Python 3.11 or later, run

~~~sh
sh Lean/GHS25/check.sh --cache
~~~

This builds both proof families, checks the module inventory, replays the two sets of kernel declarations and runs the numerical tests. Omit `--cache` when the required Mathlib modules are present. Use [check-selector.sh](check-selector.sh) for selection alone or [the complete build](../BUILD.md) for the full checkout.

To check the published comparison independently of Lean, run the following commands from the repository root with Python assertions enabled. The first needs only the standard library. The separate PDF check needs Poppler's `pdftotext`, PyMuPDF and pypdf.

~~~sh
python3 -B Lean/GHS25/check_tables.py
python3 -B Lean/GHS25/check_pdf.py
~~~

[check_tables.py](check_tables.py) recomputes the 99 entries and checks the table in [Transform.tex](Transform.tex), including the row labels, symbolic PKE terms, cases and dashes. [check_pdf.py](check_pdf.py) also compares the rendered table, checks navigation and checks 12 markers and their labels in the page 6 chart. These checks detect changes to the displayed results. They do not certify the derivation of the formulas or establish the DLWE hypothesis. The [unit tests](test_example.py) change individual entries, multipliers and headings to confirm that the checker rejects them.

To rebuild the summary, use XeLaTeX with Latin Modern and IBM Plex Sans. The vector chart is included.

~~~sh
cd Lean/GHS25
xelatex -no-shell-escape -halt-on-error GHS25.tex
xelatex -no-shell-escape -halt-on-error GHS25.tex
python3 -B check_pdf.py
~~~

[draw_plot.py](draw_plot.py) regenerates the chart with ReportLab. Set `PLEX_FONT_DIR` to the directory containing the regular and bold IBM Plex Sans fonts to match the supplied chart. The [parameter calculator](example.py) supports fresh and shared expansion. Run `python3 -B example.py --help` for the query budgets.
