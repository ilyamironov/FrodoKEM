# Multi-target security of FrodoKEM

The [paper](FrodoKEM-CCA-CPA-theorems.pdf) bounds the chosen-ciphertext advantage against salted FrodoKEM with implicit rejection. It uses the notation of [FrodoKEM, Tables 1–3](https://doi.org/10.62056/ayivom2hd). The [LaTeX source](FrodoKEM-CCA-CPA-theorems.tex) is self-contained. The [proof notes](PublicOracles.md) give the derivations omitted from the seven pages. The [CSV](FrodoKEM-bounds.csv) lists the query counts, failure inputs and additive loss for each comparison.

## Formal verification

The full reductions keep the loss terms separate. Lean also checks the arithmetic used to collect those terms in (2) and (3). The [written derivation](PublicOracles.md#from-the-full-reductions-to-2-and-3) identifies the inputs to the arithmetic lemmas. In particular, the substitution of the sharper one-pass estimate through the intermediate game comparisons is a written proof. No single Lean theorem states the entire compact reduction (3).

| Paper | What to check |
| --- | --- |
| Pages 1–2, construction and games | [Profile.lean](../FrodoSecurity/SecurityProofs/Figure5/Profile.lean) connects key generation, encapsulation and decapsulation to the byte algorithms. [Games.lean](../FrodoSecurity/SecurityProofs/Shared/Games.lean) defines the classical games. [PublicSource.lean](lean/PublicSource.lean) evaluates the quantum adversary at the challenger's table. The paper labels the real CCA branch $b=0$. Reversing the labels in the quantum game leaves the absolute difference unchanged. |
| Pages 2–3, PK-FAIL and (1) | [PublicTGame.lean](lean/PublicTGame.lean) permits a choice of user and message. [ExpansionFailure.lean](../FrodoSecurity/SecurityProofs/Figure5/ExpansionFailure.lean) relates the failure event to the noise. [ExpansionLaw.lean](../FrodoSecurity/SecurityProofs/Figure5/ExpansionLaw.lean) bounds its probability. [PublicWorst.lean](lean/PublicWorst.lean) transfers an independent-key maximum to the shared table, allowing repeated key seeds. |
| Page 3, classical reduction (2) | [cca_shared_weighted](../FrodoSecurity/SecurityProofs/Figure5/WeightCCA.lean) bounds the full loss. [weighted_table](../FrodoSecurity/Selector/FigureIdentity.lean) identifies the normalized visit weights for a positive query budget. The notes treat the zero budget separately. [classical_compact_of_overhead](lean/ReleaseClassical.lean) derives the compact expression from the full overlap terms and the component bounds. |
| Page 4, quantum reduction (3) | [publicCCA_joint](lean/PublicJoint.lean) gives both full bounds with the same selector. [PublicSigned.lean](lean/PublicSigned.lean) averages the signed differences before taking absolute values. [ReleasePhase.lean](lean/ReleasePhase.lean) sharpens the phase constant from $2$ to $5/3$. This reduces the one-pass guessing coefficient from $32$ to $80/3$ before the smaller terms are added. |
| Page 4, constants and range of (3) | [ReleaseChallenges.lean](lean/ReleaseChallenges.lean) bounds the challenge and collision terms. [ReleaseCoefficients.lean](lean/ReleaseCoefficients.lean) checks the two ranges of integer budgets. [quantum_compact](lean/ReleaseQuantum.lean) proves the scalar implication for both modes, including zero queries and the correction when $N>t^2$. Its one-pass hypothesis uses the sharper estimate. |
| Pages 4–5, expansion queries | [PublicProgram.lean](lean/PublicProgram.lean) counts queries on each path. [PublicXor.lean](lean/PublicXor.lean) allows a superposition over both domains. [PublicPrefixAverage.lean](lean/PublicPrefixAverage.lean) proves that the selector inherits the budget of one forward prefix. |
| Pages 5–6, DLWE and (4) | [PublicDLWE.lean](lean/PublicDLWE.lean) proves `publicFresh_nfDLWE` for independent noise and `publicMessage_nfDLWE` for coherent access to the shared table. The classical estimate combines the independent-noise bound with [ClassicalAccess.transfer](../FrodoSecurity/Selector/ClassicalTransfer.lean). [PublicEnd.lean](lean/PublicEnd.lean) combines the full quantum reduction with the same selector's DLWE bound in `publicCCA_nfDLWE`. |
| Page 6, change of measure | [ColumnWeights.lean](../FrodoSecurity/Selector/ColumnWeights.lean) and [ColumnFresh.lean](../FrodoSecurity/Selector/ColumnFresh.lean) give the weighted estimate. [Response.lean](../FrodoSecurity/Selector/Response.lean) uses the column coordinates $(e,-x)$, hence the response shift $\Delta_1-A\Delta_2$. [StandardDLWE.lean](lean/StandardDLWE.lean) embeds one normal-form column. The advantage is the absolute value of the signed difference in Definition 14 of the cited paper. |
| Page 7, quantum comparison | [EqualJoint.lean](lean/EqualJoint.lean) uses the full bounds. `joint640` gives a lower bound on the loss expression. `jointSingle976` and `jointSingle1344` use the single-user error bounds. `joint976` and `joint1344` take the indicated worst-user or public-selection failure bounds as hypotheses. |

### Inputs to the comparison

* In each cell $x$, the additive loss is at most $2^{-x}$. The corresponding chosen-plaintext advantage must be evaluated at the cost of that reduction. A dash means the displayed bound is vacuous. For FrodoKEM-640 the one-pass term alone reaches 512 at the stated query limits.
* The statistical column uses no hardness assumption. The [worst-user calculation](../GHS25/Correctness/correctness.py) bounds the expected maximum for independent noise and accounts for the shared encryption table. The scripts check these numerical inputs for all three profiles.
* For $u=2^{32}$, the public-choice column assumes an absolute normal-form DLWE advantage at most $2^{-33}$ for the induced distinguisher on $n$ samples with the Table 3 error law. This assumption is specific to the chosen frequency mixture and the cost of the simulation. For a single user both columns use the single-user bound.
* For FrodoKEM-640, [the Lean certificate](../FrodoSecurity/Selector/CertProof.lean) uses frequencies with $\min(j,P-j)<10$. The theorem [publicChooser640](lean/PublicEnd.lean) uses an independent-key maximum at most $2^{-118}$ and the DLWE threshold to obtain $2^{-137.35}$. The [numerical script](../GHS25/Correctness/selector.py) independently checks a cutoff of 13 for 640. Both yield an independent-noise coefficient at most $2^{-138.352}$, with potentially different distinguishers. Use the Lean mixture for 640 and the script's mixtures for 976 and 1344.
* The statistical result and the CCA reductions allow a fixed matrix generator. The DLWE step uses the ideal matrix oracle on page 5. [publicCCA_shake](lean/PublicEnd.lean) treats SHAKE as a row random oracle. The optional AES ideal-cipher and uniform-secret variants are written arguments in [the proof notes](PublicOracles.md#matrix-generation-and-the-dlwe-convention). The attack-cost figures on page 6 are published estimates. They supply no numerical DLWE advantage bound or security guarantee for a fixed implementation.

## Reproducing the tables

Run these commands from `Lean/MultiTarget` with Python 3.11 or later. The second command uses a C compiler and GMP. Add `--python` to use Python integers instead.

```sh
python3 -B bounds.py --check --tex
python3 -B ../FrodoSecurity/Numerics/FailureBounds.py
```

[bounds.py](bounds.py) checks the three failure rows, all nine comparison rows and the CSV. It applies the DLWE factor to the independent-noise coefficient and adds the shared-table correction once. The resulting probability is rounded upward before use in the second table. The classical and quantum comparisons both use the larger quantum correction. The script compares 18 classical and 36 quantum entries against the full and compact bounds. All agree to the precision shown. At these budgets the increase over the original full bounds is below 0.003 bits. See [numerics.txt](numerics.txt) for the output.

## Replaying Lean

Use Lean and Mathlib 4.36.0 and Git. Run the check from `Lean/MultiTarget` in a checkout that includes the sibling Lean packages. Lake needs local copies of the pinned dependencies or network access to fetch them. Set `CHECK_JOBS=1` to reduce the number of concurrent verification processes.

```sh
sh check.sh
```

[check.sh](check.sh) builds the imports in [dependencies.txt](dependencies.txt). In the resulting Lake environment, [verify.py](verify.py) compiles [the release modules](modules.txt) in a temporary directory, runs [Audit.lean](Audit.lean) and replays the batch in the Lean kernel. The replay covers the release modules. Their imports are built separately. The release run used local source archives at the pinned dependency revisions and cached Mathlib objects. The repository uses the pinned Git manifest in [FrodoSecurity](../FrodoSecurity/lake-manifest.json).

[verification.txt](verification.txt) records the kernel replay of 109 modules and 2,150 distinct declarations, including 1,192 theorems. The replay excluded 19 unsafe or partial declarations, none of them theorems. All 118 axiom reports from [Audit.lean](Audit.lean) list only `propext`, `Classical.choice` and `Quot.sound`.

## Building the paper

Run XeLaTeX twice to resolve the cross-references and bookmarks. The released PDF uses Latin Modern and IBM Plex Sans. The source falls back to Latin Modern Sans if IBM Plex Sans is unavailable.

```sh
xelatex -halt-on-error FrodoKEM-CCA-CPA-theorems.tex
xelatex -halt-on-error FrodoKEM-CCA-CPA-theorems.tex
```
