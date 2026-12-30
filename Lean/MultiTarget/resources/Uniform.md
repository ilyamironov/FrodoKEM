# Uniform quantum oracle circuits

[§4](../FrodoKEM-CCA-CPA-theorems.pdf) bounds the KEM advantage using the advantage of two particular CPA tests. [`familyCCA`](UniformExecution.lean) gives a family version with polynomial time and space bounds for both tests. It fixes the Frodo profile. Input length, number of users, challenges per user, query counts and workspace can grow.

**The main condition is a second generator.** Given a measured source, supply one generator for its reversible monitor and prove [`Corresponds`](UniformCCA.lean) at every input length. The result does not yet construct that generator for every uniform source. In particular the existence of a short source circuit alone does not discharge the condition.

## What to verify

1. [`Source.Family`](UniformSource.md) generates a one-lane measured oracle circuit from unary size and serialized public keys. The source can issue challenges, submit adaptive decapsulations and query both oracle interfaces. The gate set, initial state and measurement rule are fixed. A [path proof](UniformSourceFit.lean) bounds depth, active transform queries and attempted decapsulations separately by the generator clock $q$. Thus the combined probe budget used here is $t=2q$. This conservative choice can cost more than using the actual query counts.
2. [`Schedule`](UniformCount.lean) generates a stream of instructions from the public monitor input. The [input format](UniformMachine.md) includes local coins and challenge data. Neither machine reads a private oracle table or the expansion table as input. The same description must work for all completions of the input and all public setups in the theorem. Any dependence on the setup must be available through these interfaces or fixed for the family.
3. [`Refines`](UniformBridge.lean) compares the parsed instructions with the reference controller. It requires a faithful encoding on sparse labels, agreement on the prepared vector, two gate equations per probe on each live basis vector, and the correct support for the marking and decision tests. [`BasisParts.correct`](UniformBasis.lean) extends these checks to superpositions. The [monitor proof](MonitorGame.lean) then gives the readout law. The encoding is a proof witness. A program cannot call it as an instruction.
4. [`generatedCCA`](UniformGame.lean) evaluates [both machine outputs](UniformRuntime.lean) inside the games. [`binaryLoss_eq`](UniformBinary.lean) replaces the two CPA terms by tests driven by fair bits. The public theorem keeps its seed cardinality premise and the supplied upper bound on joint PK-FAIL. The resource theorem covers the CPA tests and excludes the separate selector and the challenger's internal work.

## Accounting

Let $g$ be the monitor generator's step bound, $v+1$ the number of work bits, $a$ the width of its two oracle ports and $m$ the binary extension-field width. Each transition emits at most one token. The [parser](UniformTape.lean) uses three cursors to address work wires. A token can also select a block, finish a probe, or specify a header comparison or transposition. The [pass bound](UniformCount.lean) is $P=10g+7$ leaves for the entire forward and reverse traversal including the added flags and decision.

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

* [Straight-line blocks](UniformTranslateDecode.lean) of work gates and shared expansion calls have a [wire layout and a basis proof](UniformTranslate.lean). The decoder rejects unsupported commands. It cannot handle a complete interactive session.
* [`drive_eq`](UniformControl.lean) separates each source operation from the controller update for its reply. The [reversible transition](UniformTransition.lean) uses one Toffoli per state and possible current reply. [`Family.replay`](UniformHistory.lean) reconstructs the same source program using the observed prefix. In that module, `trace_clean` computes the final controller state from a supplied path, XORs it into the destination and clears intermediate banks. It assumes the replies have already been encoded. The number of states is $(w+1)^3 u$ times a profile-dependent constant for $w+1$ source work bits and $u$ users.
* [`RowCheck.checked`](UniformRow.lean) compares one ciphertext body with encryption under a supplied public key, message and tagged seed. It queries the shared expansion twice and clears the answer register. At fixed profile and fixed public primitives it can use a [literal bank](UniformRowTable.lean) enumerating the graph of the encryption function. Its size can be exponential in the profile widths. The literal bank is independent of the expansion table.
* [`RowCheck.first`](UniformExtract.lean) uses the comparator in a fixed-length scan. It checks both presence bits, the digest and salt, and returns the address chosen by the reference controller. The price includes padding and uncomputation. See the [scan formula](Sparse.md#frodo-body-comparison).

The controller and scan are separate building blocks. For example, a compiler for an adaptive decapsulation must also construct the request from recorded data, find the public key associated with the digest, check the refusal rule, connect the sparse scan to the response, and verify the resulting reversible program against the reference controller. No theorem here composes those operations into a schedule for every measured source.

## Reproduction

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root. The [audit](../ResourcesAudit.lean) reports the axioms of the main theorems. The [statement policy](../../Tests/claims/resources.txt) checks the concrete generated games and executed costs separately, since the polynomial majorants in `familyCCA` quantify over constants and degrees. Kernel replay covers all the local resource modules and their local imports.
