# Adaptive quantum reduction and reversible encryption

## What can be compiled from the measured source?

[QAdaptive](QAdaptive.lean) runs the given generator on the public keys. Each output symbol becomes a command and a fixed bank of Toffoli gates. The compiler receives no expansion table, private hash tape or measurement outcomes. [QDispatch](QDispatch.lean) chooses the action from the live cursors. [QLower](QLower.lean) gives the command semantics, including the ordered transform queries, challenge counters, latch submission, skipped instructions and replies. The reference machine handles refusals.

The proof has three levels.

| Result | Conclusion |
| --- | --- |
| [`generated`](QAdaptive.lean) | Equality of the interactive programs for every input and every completion of the oracles. The induction in `execute_eq` covers every reply path. |
| [`compiledCCA`](QGame.lean) | The generated program, interpreted by the reference reversible controller, gives the same signed difference for each setup and readout mode. It needs the same PK-FAIL premise as the original theorem. |
| [`generated_step`](QCursorTape.lean) | For each generated cursor update, the emitted tokens parse to a gate block with the claimed action on every encoded basis vector. Running the block twice restores every state, including arbitrary superpositions. |

The [physical monitor](Physical.md) uses a common register layout. For a fixed source with work gates, shared expansion and bounded challenge requests, [`machine_corresponds`](PhysMonitor.lean) proves all basis equations for a single generated schedule. [`machineCCA`](PhysGame.lean) applies the CCA theorem to that schedule. The finite control can grow exponentially in the fixed input format.

For the full source language, [`Witness.impossible`](PhysWitnessFinal.lean) rules out a single schedule across arbitrary hidden primitive implementations. A transform, a decapsulation and a reply load suffice. The [matrix-aware compiler](MatrixAccess.md) reads each registered seed's rows and implements every source on one register using controlled rotations. [`monitor_refines`](MatEnd.lean) checks the controller, including extraction and re-encryption, for every completion. This construction enumerates both oracle tables and has no polynomial time bound. The finite token theorem requires additional gate synthesis and uniform generation.

### Cursor costs

Let $w+1$ be the number of source work wires, $u$ the number of users, $r$ the reply width and $b$ the ciphertext latch width. The four cursors use separate one-hot registers. Each reply and latch bit has one position. The [state width](QCompact.lean) is

$$C=3(w+1)+u+r+1+b.$$

Each destination receives one conditional copy on skip and one on execution. The [block](QCompactOps.lean) has exactly $2C$ Toffolis. This assumes the current input, the two polarities of each control bit and the skip controls are present. Preparing these inputs and routing each selected command are separate operations.

[`QCursorTape`](QCursorTape.lean) assigns the wires explicit indices. With $v=4(C+r+2)+2$, the parser takes $v+1$ work wires. A source clock $g$ bounds the sum of cursor block lengths by $g(3v+6)(2C+1)$ tokens. Each block parses separately. This is a size bound. It does not charge a Turing machine for emitting the stream.

### Dependence on the public setup

A [schedule](UniformCount.lean) receives no setup index. [`Corresponds.win`](QSetup.lean) proves that such a schedule forces the same conditional test probability for any two setups when the entire input is held fixed. This leaves the setup-dependent distribution of public keys and challenges unrestricted. Agreement of matrix generation on every seed suffices for transporting a proof from a single setup. The AES and SHAKE specializations specify which primitive outputs must agree.

When a finite descriptor is public before generation, [`BySetup.cca`](QPublic.lean) allows a separate schedule for each descriptor. It uses the actual machine clocks and binary coins and takes the absolute value after averaging signed differences. The result assumes the matching proof for each public descriptor. It grants no access to hidden setup information.

## Reversible FrodoPKE arithmetic

[QEncrypt](QEncrypt.lean) computes the public matrix, three noise matrices and encoded message into empty registers. It writes both ciphertext components by XOR, then reverses preparation. [`encrypt_clean`](QEncrypt.lean) relates this operation to the existing FrodoPKE encryption definition for every destination, public key, message, seed and expansion table.

* [Addition](QWordAdd.lean) uses $13d$ gate slots and $2d$ scratch bits for $d$-bit words. [Multiplication](QWord.lean) uses $14d^2+d$ slots and $3d^2$ scratch bits. The [scalar token proofs](QArithmeticBlocks.lean) cover arbitrary injective placement and preserve spectator wires and both headers. A sequence must start each operation with clean scratch.
* [Matrix arithmetic](QMatrix.lean) reuses three word registers across dot products and reverses the accumulators after each copy. [Sampling](QSample.lean) compares the low-bit-first words to the profile thresholds, and encoding routes the message bits to their high positions.
* [Public generation](QGen.lean) uses one response buffer for a block or row. A primitive call means a reversible XOR of one AES-128 block or a SHAKE128 row of $2n$ bytes. A forward call and its inverse clear the response. Reversing the matrix preparation repeats both calls.

The table evaluates [`encryptGates p 0`, `2*genCalls p` and `encryptScratch p`](QCost.lean). It counts one encryption into an arbitrary target given a supplied expansion row. With primitive price $q$, add $q$ times the call count to the local gate bound. Scratch excludes the read-only inputs, output, expansion port and internal primitive workspace.

| Profile | Generator | Local gate bound | Primitive calls | Scratch bits |
| --- | --- | ---: | ---: | ---: |
| 640 | AES | 44,962,114,496 | 204,800 | 6,300,512 |
| 640 | SHAKE | 44,935,941,056 | 2,560 | 6,310,512 |
| 976 | AES | 117,903,325,056 | 476,288 | 15,494,208 |
| 976 | SHAKE | 117,842,422,656 | 3,904 | 15,509,584 |
| 1344 | AES | 223,033,852,928 | 903,168 | 29,248,576 |
| 1344 | SHAKE | 222,918,333,440 | 5,376 | 29,269,840 |

[`checked`](QCost.lean) bounds the component counters by $510n^2d^2$ local gates plus the public calls, and scratch by $1.04 n^2 d$ bits for the specified profiles. The matrix, sampling and generator proofs use register permutations and bit operations with component costs. The scalar operations have parsed gate sequences. A flat gate listing for the entire encryption and the internals of AES and SHAKE remain outside these results.

### Coherent equality and first match

[QOracle](QOracle.lean) reads the shared expansion port, compares the body and erases the response with a second query. For every amplitude with the port initially clear, the result agrees with toggling the output by the equality predicate. The [clean comparison](QCompare.lean) uses two encryptions and $8(8n+64)d+3$ additional gates.

[QOwner](QOwner.lean) selects the first matching digest in public user order. This is the [game's tie rule](../lean/Figure5Transfer.lean), including on collisions. There is no injectivity premise. The previous game used an unspecified inverse on collisions. Off the image, the game defaults to user zero. Extraction requests always start with a registered user.

[QSelected](QSelected.lean) fetches the corresponding public key, runs the [fixed-length scan](QExtract.lean) and clears the key, owner and digest registers. [QSelectionGate](QSelectionGate.lean) proves its action on basis states and arbitrary amplitudes of the bounded sparse register. The result XORs the address selected by `Transport.select` into the destination. The scan uses four shared requests per padded slot, including uncomputation. The cost is linear in the user count and in the number of slots for fixed widths and primitive prices. The input holds the key bank, its digests, the requesting user and the ciphertext. The cost of populating those banks belongs to the surrounding controller.

## Reproduction

From the repository root run `sh Lean/MultiTarget/check.sh --resources`. The [module list](modules.txt), [axiom report](../ResourcesAudit.lean) and [release statements](../../Tests/claims/resources.txt) cover the new proofs. The statement checks track the concrete generated program, costs, XOR predicates and game terms separately.
