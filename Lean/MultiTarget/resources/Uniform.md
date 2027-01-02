# Uniform quantum oracle circuits

[§4](../FrodoKEM-CCA-CPA-theorems.pdf) bounds the KEM advantage using the advantage of two particular CPA tests. [`familyCCA`](UniformExecution.lean) gives a family version with polynomial time and space bounds for both tests. It fixes the Frodo profile. Input length, number of users, challenges per user, query counts and workspace can grow.

[Adaptive compilation](Adaptive.md) produces a typed controller from the measured source and proves both CPA branch laws. The [physical family theorem](UniformExecution.lean) requires a generated reversible monitor satisfying [`Corresponds`](UniformCCA.lean). The [physical compiler](Physical.md) proves this property for a fragment with challenge requests. A [counterexample](PhysWitnessFinal.lean) rules out the universal claim when the matrix generator varies invisibly to the monitor.

The [matrix extension](MatrixAccess.md) charges separately for loading public rows. [`MatrixOracle.familyCCA`](MatScheduleGame.lean) requires the corresponding finite-token schedule. The [full adaptive monitor](MatEnd.lean) uses exact controlled rotations. A separate [structural construction](Structural.md) gives exact finite-alphabet tapes and proves `MatrixOracle.Corresponds` at each size. A single polynomial generator works for fixed adaptive programs and dimensions, and for [specific growing workloads](RouteExample.lean). The [exhaustive event scan](RouteLower.lean) rules out extending that printer to every growing source with the same tapes. The [indexed compiler](Pulse.md) computes the event bits directly and supplies one uniform schedule per source family for all indices.

## What to verify

1. [`Source.Family`](UniformSource.md) generates a one-lane measured oracle circuit from unary size and serialized public keys. The source can issue challenges, submit adaptive decapsulations and query both oracle interfaces. The gate set, initial state and measurement rule are fixed. A [path proof](UniformSourceFit.lean) bounds depth, active transform queries and attempted decapsulations separately by the generator clock $q$. Thus the combined probe budget used here is $t=2q$. This conservative choice can cost more than using the actual query counts.
2. [`Schedule`](UniformCount.lean) generates a stream of instructions from the public monitor input. The [input format](UniformMachine.md) includes local coins and challenge data. Neither machine reads a private oracle table or the expansion table as input. The same description must work for all completions of the input and all public setups in the theorem. Any dependence on the setup must be available through these interfaces or fixed for the family.
3. [`Refines`](UniformBridge.lean) compares the parsed instructions with the reference controller. It requires a faithful encoding on sparse labels, agreement on the prepared vector, two gate equations per probe on each live basis vector, and the correct support for the marking and decision tests. [`BasisParts.correct`](UniformBasis.lean) extends these checks to superpositions. The [monitor proof](MonitorGame.lean) then gives the readout law. The encoding is a proof witness. A program cannot call it as an instruction.
4. [`generatedCCA`](UniformGame.lean) evaluates [both machine outputs](UniformRuntime.lean) inside the games. [`binaryLoss_eq`](UniformBinary.lean) replaces the two CPA terms by tests driven by fair bits. The public theorem keeps its seed cardinality premise and the supplied upper bound on joint PK-FAIL. The resource theorem covers the CPA tests and excludes the separate selector and the challenger's internal work.

## Accounting

Let $g$ be the monitor generator's step bound, $v+1$ the number of work bits, $a$ the width of its two oracle ports and $m$ the binary extension-field width. Each transition emits at most one token. The [parser](UniformTape.lean) uses three cursors to address work wires. A token can also select a block, finish a probe, specify a header comparison or transposition, or address individual response bits through two masks. The slot reserves 23 tag bits. The [pass bound](UniformCount.lean) is $P=10g+7$ leaves for the entire forward and reverse traversal including the added flags and decision.

For a single pass take $L=1$. For amplification [`counter_checked`](UniformWindow.lean) computes the least power of two $L$ with $L^2\ge 2t$. This permits an exact draw $j$ from $0$ through $L-1$ with $\log_2 L$ bits. [`window_le`](UniformWindow.lean) proves minimality among powers of two. The rounded window can change the amplification loss in §4. Use the actual $L$ in the inequality.

There are $2j+1$ passes and $j$ pairs of reflections. Put $B=(2L-1)P$. This bounds the private reads of the entire execution. A single $2Bm$-bit coefficient seed serves all passes including adjoints. The [time and storage bounds](UniformSpace.lean) use the following conservative price per leaf.

$$
K = (25a+4) + \bigl(2t+6(a+v+1)+9\bigr)
      + 4B(6m^3+2m^2+3m)+m .
$$

| Part | What is counted |
|---|---|
| [Local gates](UniformLocal.md) | Work gates, equality ladders and header transpositions with reusable scratch |
| [Flags](UniformFlag.md) | A bank of $2t+2$ bits, one controlled swap per write, phases and reflections |
| [Private oracle](UniformPrivate.lean) | Reversible Horner evaluation, answer XOR and clearing the stack. The fixed field multiplication tensor occupies $m^3$ bits. |
| [Shared expansion](UniformPorts.lean) | One external tagged XOR per call to the same table, including each inverse call |
| [Public interface](UniformClock.lean) | Machine transitions, public input, random draws, challenge calls, instruction storage and four fixed-record scans per token |

Beyond startup, the bound is at most $K+(B+2L)K$ time and $K$ additional bits or qubits. [`executed`](UniformExecution.lean) includes generating the public sizes and the source clock, and computing the iteration window. The bounds hold for every public input, seed and permissible draw. The model counts logical gates, finite-control transitions, unary counter operations, fixed-record processing and external calls. It gives no hardware timings. The record charge is a convention for interpreting a stream, without a verified bit-level implementation of the parser.

## Which parts of the translation are automatic?

| Component | Lean result |
| --- | --- |
| Full adaptive semantics | [`generated`](QAdaptive.lean) translates every source instruction. [`compiledCCA`](QGame.lean) uses the resulting program at all amplification depths. |
| Tokens | [`parse_emit`](QAssembler.lean) round-trips an execution-order listing with arbitrary probe boundaries. [Straight-line translation](UniformTranslateDecode.lean) covers work gates and shared expansion calls. |
| Control | [`generated_step`](QCursorTape.lean) checks parsed gate blocks on the current cursor and encoded reply. The [bit layout](QCompact.lean) avoids enumerating replies and latches. |
| FrodoPKE | [Parsed scalar gates](QArithmeticBlocks.lean) implement word operations. [Reversible encryption](QCost.lean) composes register operations with metered public generator calls. [Coherent comparison](QOracle.lean) uses two shared lookups. |
| Sparse extraction | [`QSelected.first`](QSelected.lean) resolves the digest owner, fetches the key and returns the reference address. [`amplitudes`](QSelectionGate.lean) covers arbitrary superpositions. The [literal implementation](Sparse.md#frodo-body-comparison) is retained as a separate reference. |

[Setup dependence](QSetup.lean) matters if the generator varies. [`BySetup.cca`](QPublic.lean) permits distinct monitor schedules for a finite public descriptor, with a matching proof for each. See the [separation proof](Physical.md#why-one-schedule-can-fail) and the [supported instructions](Physical.md#which-programs-compile).

## Reproduction

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root. The [audit](../ResourcesAudit.lean) reports the axioms of the main theorems. The [statement policy](../../Tests/claims/resources.txt) checks the concrete generated games and executed costs separately, since the polynomial majorants in `familyCCA` quantify over constants and degrees. Kernel replay covers all the local resource modules and their local imports.
