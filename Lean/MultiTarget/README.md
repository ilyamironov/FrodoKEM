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
| Pages 5–6, DLWE and (4) | [ClassicalDLWE.lean](lean/ClassicalDLWE.lean) applies `selected_rate_nfDLWE` to the normalized visits of the classical simulation. `weighted_of_fresh` invokes the [classical transfer](../FrodoSecurity/Selector/FigureTransfer.lean). [PublicDLWE.lean](lean/PublicDLWE.lean) and [PublicEnd.lean](lean/PublicEnd.lean) give the coherent-access selector and `publicCCA_nfDLWE`. In each case the test receives only a uniform matrix and a response. |
| Page 6, change of measure | [ColumnWeights.lean](../FrodoSecurity/Selector/ColumnWeights.lean) and [ColumnFresh.lean](../FrodoSecurity/Selector/ColumnFresh.lean) give the weighted estimate. [Response.lean](../FrodoSecurity/Selector/Response.lean) uses the column coordinates $(e,-x)$, hence the response shift $\Delta_1-A\Delta_2$. [StandardDLWE.lean](lean/StandardDLWE.lean) embeds one normal-form column. The advantage is the absolute value of the signed difference in Definition 14 of the cited paper. |
| Page 7, quantum comparison | [EqualJoint.lean](lean/EqualJoint.lean) uses the full bounds. `joint640` gives a lower bound on the loss expression. `jointSingle976` and `jointSingle1344` use the single-user error bounds. `joint976` and `joint1344` take the indicated worst-user or public-selection failure bounds as hypotheses. |

### Section 5 without the roots-of-unity filter

The [one-shift proof](one_shift/README.md) is an alternative to the paper's frequency argument. It uses the same games and one normal-form challenge column, but a **different distinguisher**. [ShiftColumn.lean](lean/ShiftColumn.lean) defines the test, [ShiftMoment.lean](lean/ShiftMoment.lean) proves the change of measure, and [ShiftComparison.lean](lean/ShiftComparison.lean) gives the game-level corollaries. They preserve the public-choice inputs 137.35, 198.27 and 250.14 under a gap at most $2^{-33}$ **for that test** and explicit, independently checked numerical premises. The statistical column is unchanged.

`sh check.sh` compiles and replays these proofs, including the soundness of the finite recurrence. It does not evaluate the large recurrence in Lean. Run `python3 -B one_shift/check.py` separately with a C++17 compiler and `python-flint` to check the three sets of numerical inputs. The original frequency theorems and the reproduction instructions for the published tables below remain available.

### Classical comparisons

[ClassicalCompact.lean](lean/ClassicalCompact.lean) derives the compact loss for the actual joint game from `cca_shared_weighted`, including the duplicate-key and spread estimates. [ClassicalRows.lean](lean/ClassicalRows.lean) provides the statistical and uniform-matrix routes to the same `profileTest`. [ClassicalTable.lean](lean/ClassicalTable.lean) checks the arithmetic of all 18 classical entries. [ClassicalComparison.lean](lean/ClassicalComparison.lean) instantiates these cells on the actual games in `Comparison.single_bits`, `Comparison.statistical_bits` and `Comparison.selected_bits`.

| Page 7 | Statistical input | Public-choice input |
|---|---|---|
| One user, either cap | `classicalWorst_one` and Table 4 | Same, no DLWE premise |
| 640, $2^{32}$ users | `classicalWorst` at most $2^{-118.032}$ | [classicalCCA640_bits](lean/Classical640.lean) uses the checked certificate and the single uniform-matrix gap at most $2^{-33}$; no external worst-user input |
| 976 and 1344, $2^{32}$ users | `classicalWorst` at most $2^{-175.928}$ or $2^{-227.399}$ | `classicalCCA_nfDLWE` takes a frequency certificate, a numerical bound on twice its coefficient plus the classical correction, and the induced gap at most $2^{-33}$. The script values are not Lean constructions of these certificates. |

`classicalGap` samples the matrix table independently of the seed map, plants a uniform column challenge, and averages before taking the absolute value. The transfer uses the classical read bound, not the quadratic quantum charge. The existing `MultiTarget640.classicalCCA` is a **different** result: its alternative premise is a selection bound or a **fixed-generator seeded** gap at most $2^{-32}$. Do not substitute it for the uniform-matrix result. Names beginning with `gauss` in the shared game library refer to the joint setup and row cover; the sampler here is Table 3 throughout.

### Quantum 640 at smaller query limits

[MultiTarget640.quantumCCA](lean/Frodo640Theorems.lean) now takes `A : Table p → Parallel.Strategy ...`. It uses the actual public expansion table for the adversary, the CPA tests and `publicChooser`. For $Q=3·2^{32}$ and $q_D=2^{32}$ the Table 4 loss is $2^{-35.53}$. A public selector rate at most $2^{-134}$ gives $2^{-54.99}$ or $2^{-52.58}$. `quantumCCA_dlwe` obtains these conditional bounds with a sampled matrix oracle, counted access to the key table and gap at most $2^{-33}$. **Page 7 uses much larger budgets and still has dashes for 640.**

Callers of the old theorem can use `quantumCCA_restricted`. It and the older `measuredAdv` results (`end_to_end`, `union_bound`, `selection_end_to_end`, `cca_selFail`, `table4_640`, `statistical_640`, `selected_640`, `selected_dlwe_640`, `selected_weak_640`) do not give the source adversary a T port. Their seeded-column hypothesis does not carry over to the public game.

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

[verification.txt](verification.txt) is the historical transcript for the original 109-module release at `45931d9`. The current sources also include the public 640 corollaries, the classical uniform-matrix proof, and the classical cell certificates. The [release policies](../Tests/claims/) check the selected statement shapes and choice sites before replay. Replay checks transitive axiom dependencies of **all** safe release declarations, not just the printed reports. `check.sh` also checks both comparison tables.

## Building the paper

Run XeLaTeX twice to resolve the cross-references and bookmarks. The released PDF uses Latin Modern and IBM Plex Sans. The source falls back to Latin Modern Sans if IBM Plex Sans is unavailable.

```sh
xelatex -halt-on-error FrodoKEM-CCA-CPA-theorems.tex
xelatex -halt-on-error FrodoKEM-CCA-CPA-theorems.tex
```
