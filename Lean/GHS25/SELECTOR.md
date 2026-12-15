# Public selection in the GHS25 quantum proof

Start with [seeded_frodo_selector](../FrodoSecurity/Selector/Source.lean) and the [audit](../FrodoSecurity/Selector.lean). The theorem concerns the explicit-rejection transform with independent public matrices and a shared ideal expansion table. It bounds the average of the absolute per-table IND-CCA biases. The selector is a refinement of the failure analysis in GHS25 Theorem 5.

## Two query counts

Let $q_G$ cap public calls to the encryption hash. Let $q_{\rm XOF}$ cap adversarial lookups in the tagged expansion table, including preparation, controls and mixed-tag queries. A query gives access to one full raw tape. This unit is different from a SHAKE permutation or output block.

| Quantity | Sufficient cap | Reason |
|---|---:|---|
| $b_K$, key-tag access in the selector | $q_{\rm XOF}$ | With the encryption subtable fixed, only adversarial lookups can reach the hidden key labels. |
| $b$, either tag in a forward or inverse monitor pass | $q_{\rm XOF}+2q_G$ | Erase the old cached expansion at the queried address, apply $G$, then fill the new entry. |

The monitor receives the challenge ciphertexts on its input tape. The extraction scan can use the cache. Neither processing the challenges nor scanning the database is free in running time. The bounds describe query complexity. They do not give a gate count for implementing a random table.

## Which error rate enters the proof?

Choose a uniform public $G$ slot and measure its address in the screened public simulation. Report the owner of the public key. Give abstention weight zero, including an unused slot or a zero query cap. The output distribution uses public information. The analysis weights each reported user by its conditional failure probability.

Let $u$ count users, $I$ key seeds and $R$ encryption seeds. Assume $u\le I$. Write $\delta_1$ for a single-user upper bound, $B_*$ for an upper bound on the expected maximum with fresh words, and $\delta_*$ for the fresh selector coefficient from the finite frequency sum. Let $e_{\rm sel}$ bound the absolute acceptance gaps for the plain and shifted single-column tests. The tested LWE input always uses the original coefficient law.

$$
\delta_{\rm sel}^{\rm seed}\le
(1+2u e_{\rm sel})\delta_*+
B_*\left(\frac{\binom u2}{I}+\frac{4q_{\rm XOF}^2u}{I}\right)
+\sqrt{\frac{u\delta_1}{R}}.
$$

The terms after the fresh bound pay for repeated key labels, coherent access to the hidden key entries, and the empirical rate on the encryption table. Only the first term depends on the extra LWE gap. The selector runs outside the amplification loop.

For $q_D$ decapsulations, ciphertext spread bound $\epsilon$ and expected peak salt multiplicity bounded by $\tau$, put

$$
\Phi(x)=\left(2q_G\sqrt{2x}+2q_D(1+\sqrt{\tau})\sqrt{\epsilon}\right)^2 .
$$

Let $D_0$ be the displayed rate bound at zero gap. The theorem uses $\Phi$ of the full rate bound. [selector_price_scale](../FrodoSecurity/Selector/Scale.lean) also justifies the looser linear accounting $\Phi(D_0)+2u\Phi(D_0)e_{\rm sel}$. There is no rewind multiplier on this coefficient.

## What the machine proof covers

| Step | Entry points |
|---|---|
| Query-weighted search in the fork's game | [Tree.selector_uniform](../FrodoSecurity/Selector/ForkSearch.lean), [output_subprobability, failure_selection and theorem5_selection_user](../FrodoSecurity/Selector/ForkGame.lean) |
| One-column tests, shift, frequency envelope and change of measure | [selected_rate_lwe](../FrodoSecurity/Selector/Frodo.lean), [column law](../FrodoSecurity/Selector/Column.lean), [finite moments](../FrodoSecurity/Selector/Holder.lean), [frequency sum](../FrodoSecurity/Selector/Frequency.lean) |
| Frodo coefficient and failure laws | [word sampler](../FrodoSecurity/Selector/Sampler.lean), [raw tapes](../FrodoSecurity/Selector/TapeLaw.lean), [conditional decryption error](../FrodoSecurity/Selector/Single.lean), [reference profile expressions](../FrodoSecurity/Selector/Profile.lean) |
| Planting and empirical errors | [Prefix.weighted](../FrodoSecurity/Selector/ForkPrefix.lean), [SeedPrefix.transfer](../FrodoSecurity/Selector/SeedPrefix.lean), [selectedRate_bound](../FrodoSecurity/Selector/Price.lean) |
| Tagged tables in the CCA game | [Actual.rate_eq](../FrodoSecurity/Selector/Actual.lean), [Actual.frodo](../FrodoSecurity/Selector/ActualFrodo.lean), [Public.frodo](../FrodoSecurity/Selector/Concrete.lean) |
| Query counts, extraction, forward and inverse execution | [Prefix.capped and Monitor.capped](../FrodoSecurity/Selector/Budget.lean), [fork G gate](../FrodoSecurity/Selector/ForkG.lean), [record_correct](../FrodoSecurity/Selector/ForkCache.lean), [Logical.readout](../FrodoSecurity/Selector/ForkSequence.lean), [onePass_of_counted](../FrodoSecurity/Selector/OnePass.lean) |
| Composition | [fresh and seeded reductions](../FrodoSecurity/Selector/CCA.lean), [seeded_selector_bound](../FrodoSecurity/Selector/Final.lean), [seeded_frodo_selector](../FrodoSecurity/Selector/Source.lean) |

## What an application must supply

The fork permits an arbitrary function from tables to adversaries. A gate chosen separately for each table could encode the whole table. The original three query caps cannot rule this out. The new theorem quantifies over counted simulations. It does not synthesize those simulations for an arbitrary family.

- Supply a [prefix model](../FrodoSecurity/Selector/SeedPrefix.lean) with at most $q_{\rm XOF}$ adversarial instructions. For each fixed table, key-label list and user, its output probability must equal that of the measured public simulation, averaging the other tapes. This is the premise named **reported**.
- With independent raw key tapes and an independent expansion table, the conditional output distribution must come from a public rule on the matrices and public columns. This is **publicLaw**. [PublicCircuit.toPublic](../FrodoSecurity/Selector/PublicCircuit.lean) gives a structural alternative for the general theorem.
- Supply a [logical monitor](../FrodoSecurity/Selector/Source.lean) with at most $q_{\rm XOF}$ source lookups and $q_G$ compressed reads. On each fixed public input and table its readout must agree with the fork's unamplified plan. The compiler constructs the cache and derives the two-direction query bound.

These are implementation and distribution identities. No premise upper-bounds the selected failure rate. The other inputs include the ordinary game and size conditions, the sampler and failure law, single-user and expected-maximum estimates, and LWE gaps at resources covering the simulations. The proof keeps the column and row costs of the monitor separate from the selector tests. The profile theorem fixes the exact finite expressions at $2^{32}$ users. The decimal enclosures and sharpened worst-user estimates are separate integer calculations. The ideal-table proof makes no claim about a fixed SHAKE or AES implementation.

## Recheck

From the repository root with Lean 4.36.0, run

~~~sh
sh Lean/GHS25/check-selector.sh --cache
~~~

Omit the cache flag if the Mathlib dependencies are present. The script compares the manifest with the sources and audit imports, builds the Selector target, checks transitive axioms and replays the listed proof terms with the fork's kernel replay utility. The original default build target is unchanged.
