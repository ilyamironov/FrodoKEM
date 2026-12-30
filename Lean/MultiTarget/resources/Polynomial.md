# Polynomial time and space for the CPA tests

A family of counts $f$ is [polynomially bounded](Polynomial.lean) if there are constants $C,k$ with $f(n)\le C(n+1)^k$ for every input size $n$. Use the same size parameter for the source, the public inputs, the primitive implementations and the simulation. Bounds are uniform over public inputs, oracle replies, randomness and execution paths. Resource claims are relative to an external shared expansion oracle. The challenger pays for its own key generation and challenge encryptions.

The paper has three fixed Frodo profiles. The family statements allow counts and widths to vary. For example, issuing all $uc$ challenges takes polynomial time only if their number is polynomial in the chosen size parameter. A polynomial in $c$ can be exponential in the bit length of $c$.

## Classical test

Let $a$ bound ordinary source steps, $b$ bound source calls to the shared oracle and $x$ price one shared call. For a source satisfying [`Reads b a`](SharedClassical.lean), [`lazy_access`](OracleCost.lean) proves three bounds on the same computation.

* At most $b+a^2$ shared calls pay for the source and the re-encryption scans.
* The private cache has at most $5a+1$ entries, including a conservative allowance for draws. An array scan suffices.
* The local controller charges for the replay history, public log, challenge calls and decapsulation checks.

[`classical_oracle_preservation`](OracleCost.lean) proves polynomial time and space under [`ClassicalPrices`](Preservation.lean) and polynomial bounds on $a,b,x$, the number of users, the per-user cap, cache operation price and row width. The extra work for the shared oracle is $(b+a^2)x$ when those calls are priced separately. The source and setup charges include the program, preprocessing and any advice. Each unit price covers the longest applicable input. [Lazy.md](Lazy.md) gives the cache law, the weighted premise for each variant and the condition for resolving a tie by taking the first match.

## Quantum test

Fix the public keys, fallback words, salts, challenge bodies, pads and candidate messages. These are the inputs to [`PublicData`](SeededGame.lean). The monitor builder cannot inspect the expansion table or private random functions. Its program has two oracle interfaces.

* The [shared expansion circuit](Shared.md) XORs a tagged answer into the query register. The game stores the table in its mathematical public view. The evaluator uses it only to interpret these calls.
* A [private lookup](PrivateProgram.lean) reads a digest, prekey or final hash at a serialized address. The remaining derivation output, the encryption seed, belongs to the [sparse database](Sparse.md).

### How much private randomness?

Let $r$ bound private lookups in one execution of the reversible monitor. Let $L=1$ for one pass and use the number of possible iteration choices for amplification. At most $q=(2L-1)r$ private lookups occur, counting adjoints. Let $m$ be the [binary field width](../../FrodoSecurity/SecurityProofs/Quantum/Figure5/LimitedEncoding.lean), which accommodates the longest serialized address and the output coordinates.

[`full_eq`](CoinGame.lean) moves the independent random functions past the challenge and combines them on their disjoint domains. [`Program.same`](PrivateProgram.lean) proves that sampling $2q$ field coefficients gives exactly the same average acceptance probability. Each gate entry depends on at most one address per lookup. Amplitudes therefore have degree at most $q$, and squaring the amplitudes doubles the degree. The argument applies separately to every iteration choice, with a single seed reused across the forward and inverse calls.

[`uniform_coefficients`](OracleCost.lean) samples this seed from $2qm$ uniform bits. [`bit_eval` and `query_count`](FiniteCoins.lean) identify the coordinate computation and count two reversible Horner sweeps plus a copy. They charge $4q(6m^3+2m^2+3m)+m$ gates per evaluation. Charge separately for address preparation, encoding and any work or advice needed to supply the field basis. The permutation implementing the public wire layout also needs a cost bound.

### What must a caller prove?

1. Supply a builder and prove [`Shared.Implements`](SharedGame.lean) for its [full-table interpretation](SeededGame.lean). This asks for equality of the conditional **one-pass** win probability on each input. Lean derives both amplified and one-pass output laws. [`shortJoint_eq`](SeededGame.lean) preserves the signed comparison, including the average over the public setup.
2. Give [`BoundedMonitor`](OracleCost.lean) bounds on the program's private calls, shared calls, local instructions and workspace. Include coherent re-encryption calls made during extraction and cleanup. A fixed gate cannot use a table-dependent subroutine without exposing its queries. Count preparation, controlled selection among branches, reflections and inverses. Each private lookup lowers to a charged local operation once its seed is fixed.
3. Justify the [prices](QuantumPreservation.lean). The conservative local price sums the upper prices for one local instruction, one private lookup, one sparse read and one extraction. The front charges cover public I/O, construction, code, any advice, index sampling and final measurement. The model charges one unit per random bit and reserves separate storage for the input banks, the seed, the monitor and scratch. The shared oracle's own storage is external.

[`publicCCA_cost`](OracleCost.lean) places this test in the full joint inequality and bounds the charged work and storage for every input, draw and seed. [`monitor_preservation`](OracleCost.lean) proves polynomial growth for those costs when the per-pass counts, widths, prices, setup and amplification window are polynomial. [`both_modes`](QuantumPreservation.lean) covers the smallest positive window with $L^2\ge 2(Q+q_D)$ and the one-pass case.

Two supporting theorems in [OracleCost.lean](OracleCost.lean) help verify a budget. `packed_preservation` derives polynomial register width from the flag, response, source workspace, history depth and label widths, and the sparse cell parameters. `trace_preservation` bounds the actual compiled visit trace from the probe and candidate counts and per-instruction rates. Neither theorem supplies an efficient circuit for selecting an arbitrary branch or preparing an arbitrary input state.

## Scope

The results prove resource preservation in the stated oracle and primitive cost models. The repository still needs a uniform, costed implementation of the complete quantum monitor for a given source family to discharge the builder premise. An unrestricted strategy indexed by the whole table need not admit one. The [classical tie rule](Lazy.md) is a separate implementation obligation. The results do not supply hardware timings, finite-precision errors, selector costs or a concrete security estimate.
