# A uniform measured adversary

[`Source.Family`](UniformSource.lean) fixes the Frodo profile $p$. At size $n$ there are $u(n)>0$ users and $w(n)+1$ work bits. A deterministic [generator](UniformMachine.lean) reads unary $n$ and the actual [serialized public keys](UniformInput.lean) and emits an instruction string. Two additional generators on unary $n$ produce the workspace and clock bounds in unary. These requirements exclude hidden advice through a sequence of register widths or stopping times.

## Which circuits does this cover?

The interpreter returns the game's [`Parallel.Strategy`](../../FrodoSecurity/SecurityProofs/Quantum/Figure5/MeasuredMultiParallel.lean) with one lane and a fixed computational basis input. The alphabet is finite for each fixed profile. Four cursors address the user and three individual work wires. Each cursor can advance cyclically, and a single instruction resets all four. Their indices require no arbitrary permutation of the work register.

* Local operations are $X$, CNOT, Toffoli, Hadamard, $T$, $T^\dagger$, a header comparison and a controlled transposition of two specified header values. The [bit circuits](UniformLocalCost.lean) give prices and cleanup for the latter two.
* One instruction invokes a coherent tagged transform query. Another invokes the shared expansion table on its dedicated address and answer wires. A [fixed reindexing](UniformSource.lean) groups the two ports as a single header. The generator cannot inspect either table.
* Challenge and decapsulation responses replace a classical bank. An instruction can XOR any one response bit into a work wire. An allowed decapsulation stores a leading one followed by the reply, while refusal stores zeros. A challenge stores a leading one, the body, the salt and the key.
* Measuring a selected work wire skips the next instruction on zero. The final output reads one work wire. A ciphertext can be a constant in an emitted instruction or the contents of a classical latch. A measured one followed by `flipBit` toggles a specified latch position. Repeating this pair of instructions writes an adaptive request. The `submit` instruction sends the two matrices and salt to the chosen user. The latch can be reused or cleared. [`ciphertext_roundtrip`](UniformSourceCost.lean) proves every typed ciphertext can be represented.

## How to check the cost

[`Family.scheduled` and `Family.fit`](UniformSourceFit.lean) follow every response and measurement outcome. The generator's step bound caps the instruction count, the transform depth, the number of active lanes and attempted decapsulations separately. The compiler still counts skipped symbols against the generator's budget.

[`Family.priced`](UniformSourceCost.lean) charges the gates in the game program, including the costs of register comparisons and swaps. Each external oracle invocation counts once. A challenge or decapsulation also reserves a user register, two passes over the response width and a scan of the ciphertext latch. The client pays for its own interface, with the challenger doing the internal key generation, encryption and decryption. [`Family.preservation`](UniformSourceCost.lean) proves polynomial bounds for execution, generation and storage assuming a polynomial user count. The source memory estimate includes the input and output tapes, the three generators' workspaces, the port and work registers, local scratch, the cursors, the response bank and the ciphertext latch. The execution allowance includes a scan of the live wires per emitted symbol.

These are asymptotic bounds at fixed $p$. In particular, the generator alphabet permits a fixed-profile ciphertext or header in a symbol. The output tape pays a binary symbol width and an occupancy bit at each position. The control state uses a one-hot representation. A source certificate alone gives no implementation of the reduction's own reference operations.
