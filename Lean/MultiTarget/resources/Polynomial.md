# Polynomial time and space for the CPA tests

A family of counts $f$ is [polynomially bounded](Polynomial.lean) if there are constants $C,k$ with $f(n)\le C(n+1)^k$ for every input size $n$. Use the same size parameter for the source, the public inputs, the primitive implementations and the simulation. Bounds are uniform over public inputs, oracle replies, randomness and execution paths. Resource claims are relative to an external shared expansion oracle. The challenger pays for its own key generation and challenge encryptions.

The paper has three fixed Frodo profiles. The family statements allow counts and widths to vary. For example, issuing all $uc$ challenges takes polynomial time only if their number is polynomial in the chosen size parameter. A polynomial in $c$ can be exponential in the bit length of $c$.

## Indexed classical test

[`polynomial`](IndexFamily.lean) covers the [time and storage bounds](Indexed.md) of [`cca_joint_indexed`](IndexJoint.lean). The source must bound its own computation, ordinary requests, tagged reads and public hash-input lengths. The proof charges trie operations and [FrodoPKE encryption](IndexEncryption.lean), with explicit surcharges for externally priced services. The indexed phase visits at most one digest group per public derivation query.

## Classical scan

Let $a$ bound ordinary source steps, $b$ bound source calls to the shared oracle and $x$ price one shared call. For a source satisfying [`Reads b a`](SharedClassical.lean), [`lazy_access`](OracleCost.lean) proves three bounds on the same computation.

* At most $b+a^2$ shared calls pay for the source and the re-encryption scans.
* The private cache has at most $5a+1$ entries, including a conservative allowance for draws. An array scan suffices.
* The local controller charges for the replay history, public log, challenge calls and decapsulation checks.

[`classical_oracle_preservation`](OracleCost.lean) proves polynomial time and space under [`ClassicalPrices`](Preservation.lean) and polynomial bounds on $a,b,x$, the number of users, the per-user cap, cache operation price and row width. The extra work for the shared oracle is $(b+a^2)x$ when those calls are priced separately. The source and setup charges include the program, preprocessing and any advice. Each unit price covers the longest applicable input. [Lazy.md](Lazy.md) gives the cache law and each variant's distributional premise. A single pass keeps the least matching address. [`profile_answer_cost`](LazyLocal.lean) bounds the number of inspected bit positions per entry by the address length plus one. This rule also defines the [reference reply](../../FrodoSecurity/SecurityProofs/Figure5/ResidualFlow.lean). On ambiguous histories it can differ from the former arbitrary choice. The revised reduction covers these histories.

## Quantum test

Fix the public keys, fallback words, salts, challenge bodies, pads and candidate messages. These are the inputs to [`PublicData`](SeededGame.lean). The monitor builder cannot inspect the expansion table or private random functions. Its program has two oracle interfaces.

* The [shared expansion circuit](Shared.md) XORs a tagged answer into the query register. The game stores the table in its mathematical public view. The evaluator uses it only to interpret these calls.
* A [private lookup](PrivateProgram.lean) reads a digest, prekey or final hash at a serialized address. The remaining derivation output, the encryption seed, belongs to the [sparse database](Sparse.md).

### How much private randomness?

Let $r$ bound private lookups in one execution of the reversible monitor. Let $L=1$ for one pass and use the number of possible iteration choices for amplification. At most $q=(2L-1)r$ private lookups occur, counting adjoints. Let $m$ be the [binary field width](../../FrodoSecurity/SecurityProofs/Quantum/Figure5/LimitedEncoding.lean), which accommodates the longest serialized address and the output coordinates.

[`full_eq`](CoinGame.lean) moves the independent random functions past the challenge and combines them on their disjoint domains. [`Program.same`](PrivateProgram.lean) proves that sampling $2q$ field coefficients gives exactly the same average acceptance probability. Each gate entry depends on at most one address per lookup. Amplitudes therefore have degree at most $q$, and squaring the amplitudes doubles the degree. The argument applies separately to every iteration choice, with a single seed reused across the forward and inverse calls.

[`uniform_coefficients`](OracleCost.lean) samples this seed from $2qm$ uniform bits. [`bit_eval` and `query_count`](FiniteCoins.lean) identify the coordinate computation and count two reversible Horner sweeps plus a copy. They charge $4q(6m^3+2m^2+3m)+m$ gates per evaluation. Charge separately for address preparation, encoding and any work or advice needed to supply the field basis. The permutation implementing the public wire layout also needs a cost bound.

### From local programs to the joint inequality

Let $t=Q+q_D$. The [source interface](MonitorGame.lean) requires one script for every public input. The script must work for every completion of that input by the hidden tables. Its proof, `Parts`, compares operations with the actual controller produced by the source strategy. It uses a basis encoding that is injective on labels with at most $2t$ occupied seed cells.

1. Supply [source preparation and the prefix](Prep.md) before the first probe. Their composition must prepare the encoded input on the specified initial label. The proof uses no implementation of the reference plan's arbitrary unitary extension.
2. Supply the preparation, predicate and reference programs for each probe, plus the final decision. [`Matches` and `Compatible`](MonitorMatch.lean) specify the required forward action on the subspace with at most $2t$ occupied cells. For a predicate, projecting away the marked outcomes must commute with the program in the stated encoding. A [synchronized schedule](Dispatch.md) can implement a merge of branches using a common program controlled by history bits.
3. Bound the number of instructions in each supplied program and the width of its registers. Justify the [primitive prices](QuantumPreservation.lean), including address calculations, coherent re-encryption, flag writes, phases, reflections and cleanup. The front charges cover construction, public I/O, advice, index sampling and measurement. The shared oracle stores its own table externally.

[`checked`](MonitorLogic.lean) derives the reverse action from unitarity and the database growth bound. [`Script.run`](MonitorAssembly.lean) identifies the emitted first-hit circuit with the monitored process. [`assembled`](MonitorGame.lean) proves one-pass agreement. The [compiler's budget](MonitorWork.md) covers both sweeps and their flag register. Thus [`compiledCCA`](MonitorCost.lean) derives both former monitor hypotheses of [`publicCCA_cost`](OracleCost.lean) and places the compiled test in the joint inequality. [`shortJoint_eq`](SeededGame.lean) preserves the signed comparison averaged over the public setup.

[`script_preservation`](MonitorPoly.lean) proves polynomial time and space for every seed and draw when the component lengths, input and register widths, query budgets, rates, setup costs and amplification window are polynomial. [`both_modes`](QuantumPreservation.lean) covers one pass and the smallest positive $L$ with $L^2\ge 2t$. [`wires_preservation`](PrepScript.lean) bounds the packed register from the history depth and the sizes of its component labels.

## Uniform oracle circuits at fixed profile

[The uniform version](Uniform.md) replaces the abstract prices by a finite instruction set and a machine model for both generators. [`familyCCA`](UniformExecution.lean) fixes the source and reversible presentation for all input sizes. It uses the least power of two satisfying the amplification inequality. [`generatedCCA`](UniformGame.lean) puts the output of the source machine and the bit-sampled test of the monitor machine in the same game bound. A proof of [local agreement](UniformBridge.lean) is required for every size and public setup.

## Scope

A strategy of type `Table p → Parallel.Strategy ...` can choose an arbitrary initial state after inspecting the whole table. It can also assign unrelated gates to exponentially many histories. Query counts alone cannot pay for either operation. The abstract cost theorems require justification of the prices. The uniform version derives the prices for the emitted instructions. In both cases the implementer must supply the reversible presentation and prove its agreement with the source. Neither result gives hardware timings, finite-precision analysis or a cost for the separate selector.
