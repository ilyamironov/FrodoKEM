# What a physical monitor can implement

[`Corresponds`](UniformCCA.lean) asks one generated schedule to implement the reference controller for every completion of its public input. The source and the controller can use shared oracle interfaces. The schedule has no input identifying the implementation of the public matrix generator.

The [matrix-aware interface](MatrixAccess.md) supplies the rows for the registered seeds. It admits an exact monitor for all opcodes with controlled one-qubit rotations. The [indexed compiler](Pulse.md) supplies a uniform finite-token schedule for every opcode on this interface.

Two Lean theorems delimit the original interface.

| Theorem | Quantifiers and conclusion |
| --- | --- |
| [`Physical.machine_corresponds`](PhysMonitor.lean) | Fix a profile, source, work width, user count and challenge quota. For the supported instructions and budget below, the generated schedule satisfies `Corresponds` at every unary input size, for every family of primitive implementations. |
| [`Witness.impossible`](PhysWitnessFinal.lean) | For each profile there is a three-instruction source and a pair of hidden primitive implementations for which **every** schedule fails `Corresponds`, for every width function and input size. |

## Why one schedule can fail

The [source](PhysWitness.lean) runs a transform query, requests decapsulation of a fixed ciphertext and loads reply bit 1. There is one user, one challenge slot and no challenge request. Hold the exposed data, private hash tape and shared expansion table fixed.

1. [`Corresponds.forward_eq`](PhysSetup.lean) forces equality of the reference decisions in the two setups. Both equal the probability measured after running the same physical script forward with marking disabled. This argument allows the layout witnesses in the two setups to differ.
2. The [two primitive records](PhysGen.lean) return constant bytes 0 and 1 respectively. The shared sampler row consists of bytes `0x50`. The test ciphertext uses the first generator. The second generator changes the first ciphertext coefficient for every message and seed.
3. With the first generator a matching row has positive probability. With the second there is no match. The [reply table](PhysGenTable.lean) makes the selected bit one on a hit and zero on fallback. [`Witness.separation`](PhysWitnessFinal.lean) proves the strict inequality between these two reference decisions.

These are test functions allowed by the type `Ietf.Primitives`. No claim about the behavior of actual AES or SHAKE follows. The contradiction concerns the universal quantifier over hidden setups. For a fixed public generator, or when schedules receive a [public descriptor](QPublic.lean), this pair gives no obstruction. The [new regression](MatRegression.lean) checks the strict inequality on the compiled monitor using the row interface.

## Which programs compile to tokens

[HeaderGate.corresponds](MatHeaderMonitor.lean) includes header reads and swaps. It handles requests beyond the challenge quota by recording the abort. Its [decoder](MatHeaderDecode.lean) accepts all opcodes except transforms, observations, decapsulations and latch submissions. The source and public dimensions are fixed. [header_corresponds](MatCorresponds.lean) lifts this schedule to the matrix interface.

The earlier compiler has a smaller domain.

[`Simple`](PhysHeight.lean) admits work gates, cursor updates, latch edits, shared expansion, challenge requests and loads from the latest reply. It excludes `transform`, `observe`, `decap`, `submit`, `read` and `swap`. In particular these programs cannot inspect or swap the oracle header. The number of challenge instructions must fit one user's quota. This sufficient condition counts requests across all users.

The [decoder](PhysChallenge.lean) looks up a challenge's body, salt and returned key by user and issuance number. [`replies_success_empty`](PhysSuccess.lean) proves it always succeeds under the stated conditions. [`emit`](PhysEmit.lean) extracts that successful stream. [`read_challenge`](PhysMonitor.lean) instantiates the proof on a challenge, a load and three quantum gates.

For a fixed work width and a source independent of the public input, [`monitor`](PhysCompile.lean) also provides a simpler generator when the original [straight-line decoder](UniformTranslateDecode.lean) succeeds. It returns `none` on rejection. Its user count and quota may vary with the size parameter. For sources that vary with the public keys or size, [`reply_corresponds_of_words`](PhysReplies.lean) takes a generator whose output equals the decoded stream. This last theorem verifies the stream and leaves construction of the variable-size generator to the caller.

## Registers and cost

The [layout](PhysLayout.lean) puts the source ports and work bits, message comparison bit, message, sparse seed cells, history, scratch and answer in a single register. [`unpack_label`](PhysLayoutRead.lean) specifies its projections. For arbitrary measured sources, [`height_le`](PhysLayoutCost.lean) bounds the history by twice the source clock. The allocation is polynomial at a fixed profile. These layout results also apply to programs outside `Simple`.

For the supported fragment the history height is zero. The [boot block](PhysStart.lean) executes all the work and expansion calls. The [padded probes](PhysFlat.lean) are unmarked identities. The [two-gate decision](PhysDecision.lean) tests both the final work bit and the message comparison bit. The latter is necessary because the basis equations cover labels beyond the reachable states. [`machine_decision`](PhysGame.lean) gives equality of forward decision probabilities, and [`machineCCA`](PhysGame.lean) applies the CCA bound to the generated schedule with the original failure premise.

For a source of length $s$, the fixed printer uses $g=s+1$ steps and the schedule has $q=2g$ probes. The sparse bank reserves $2q+2$ slots. With $W$ the work width passed to the parser, [`machine_tokens`](PhysMonitor.lean) bounds the stream by $(3W+6)(s+q+3)$ tokens. The answer bit is at index $W$.

The [finite generator](PhysFinite.lean) skips the unary size prefix, reads the public record and emits its precomputed stream. For unary size $n$, record length $N$ and maximum stream length $K$, its clock is $n+N+K+3$. Its control table can be exponentially large in the fixed format sizes. The token bound gives no polynomial bound on constructing that table as the format varies.

## Verification

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root. The [axiom report](../ResourcesAudit.lean) covers the original and matrix-aware interfaces. The [statement policy](../../Tests/claims/resources.txt) checks the concrete decision equality, CCA bound, token count and strict inequality. Checking these conclusions directly avoids treating the existential layout inside `Corresponds` as evidence of a specific algorithm.
