# Shared expansion access

The challenger fixes one expansion oracle for the whole game. A request consists of a key or encryption tag and a seed. Its answer is the corresponding byte row of `Figure5Expansion.Table`. Repeating a request returns the same row. A key request and an encryption request at the same seed have different addresses.

[Shared.lean](Shared.lean) defines the response format and proves that padding followed by unpacking preserves every table. The raw interface used elsewhere in the repository has two buffers per address. A caller of `Shared.read` sees just the buffer selected by the tag. `Program.publicKey_eq` and `Program.encryption_eq` show that one lookup and one local operation suffice for the respective Frodo primitives. The local operation includes all the matrix and sampling work. Public key generation and challenge encryption belong to the challenger. The simulator pays for its own re-encryptions.

## Classical simulation

For fixed public parameters and keys, [`Reads b a`](SharedClassical.lean) requires one control tree for all expansion tables. Each path permits at most $b$ tagged lookups and $a$ ordinary operations. A request may depend on previous answers. An ordinary operation includes private draws, hash requests and attempts to challenge or decapsulate, including refusals. `Reads.raw` gives the existing `GHS.XBudget` judgment and `Reads.ordinary` gives the step premise used by the lazy implementation. With $b=0$, `Reads.independent` proves that the same source computation runs under every table.

[`Shared.experiment`](SharedStream.lean) proves that the actual `Lazy.experiment` needs at most

$$
b+a^2
$$

tagged reads on any path. The log starts empty and grows by at most one record per source step. A scan consumes one encryption row for each stored seed. This implementation reads even on a failed parse. There are at most $a$ scans of at most $a$ records. `Program.answer_eq` checks the exact answer, including the original choice between multiple matches. The challenge operation is external. The proof tracks all possible replies, including those that never occur.

If a tagged lookup costs $x$, add at most $(b+a^2)x$ to local and cache costs when those prices exclude expansion accesses. A scan of length $s$ has at most $s$ row operations and one final selection. Include the cost of parsing, re-encryption and tie selection in the local prices. The scan can discard each row after processing it. The stored seeds still occupy space in the log. [LazyJoint.lean](LazyJoint.lean) connects the lazy experiment to the joint CPA game.

## Coherent simulation

[`Circuit`](SharedQuantum.lean) has four constructors. A fixed unitary is independent of the oracle. A lookup XORs the encoded row into an answer register, preserving the address and remaining wires. Sequence composes circuits and inverse takes the adjoint. `query_apply` gives the action on arbitrary amplitudes and `reversible` proves both query budgets. A zero-query circuit is table-independent.

A monitor fixes a circuit, initial basis label and acceptance set. For one execution let $q$ count lookups and $l$ count local unitaries. With iteration index $j$, [`amplify_run`](SharedQuantum.lean) proves equality of the executed state with the state used in the amplification proof. There are $j+1$ forward passes, $j$ inverse passes and $2j$ local reflections. For $0\le j<L$, with $L=1$ in one-pass mode, uniform prices $x$ per lookup and $y$ per local unitary give

$$
\text{queries}\le (2L-1)q,\qquad
\text{work}\le (2L-1)(qx+ly)+2(L-1)y .
$$

Prices must cover both directions, including routing and encoding. The local price must cover the reflections as well. A local unitary may be expensive. The same register is reused in each pass. With basis $I$, reserve $\lceil\log_2 |I|\rceil$ logical qubits, including the address and answer wires, plus scratch. The oracle's own storage is external. Charge separately for the public inputs, private tapes, challenge interface, iteration draw, circuit construction, program and final measurement.

[SharedGame.lean](SharedGame.lean) exposes the builder's input. It consists of public keys, digest and fallback tapes, salts, auxiliary coins, challenge bodies and candidate messages. The original experiment carries the common table in its public view. The adapter projects that view to the builder's input and supplies the table only to the interpreter.

The quantum result is conditional. For each public setup, supply one builder with uniform bounds and prove `Implements`, equality of one-pass acceptance probabilities for every fixed input and table. [`Monitor.readout`](SharedReadout.lean) then proves equality of Boolean output laws for both modes. `branch_eq` preserves each challenge bit separately, `joint_eq` preserves the signed comparison under the public setup average, and `account` bounds work and register width on the same builder. These theorems do not construct a bounded implementation for an arbitrary table-indexed source. The [dense construction](Dense.md) uses a different input model and does not discharge this obligation.
