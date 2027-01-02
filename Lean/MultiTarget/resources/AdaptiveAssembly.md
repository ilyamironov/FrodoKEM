# Adaptive instruction assembly on the padded register

The mixed circuit handles the full adaptive language. Its first stage is the
[elementary selection circuit](FlatSelect.md). Its second stage contains 24
explicit raw-bus queries interleaved with 25 local unitary blocks. Lean proves
the combined action on all live inputs, cleanup and correspondence of the
monitor decoded from one binary output. The 25 local blocks are defined from the public data in
Lean. Their elementary implementations and a printer for those implementations
remain open.

## Which theorem applies?

Names below start with
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route`.
The proof fixes a Frodo profile, a uniform source family and size generators.
Users and challenge capacities are positive. The clock q and work parameter w
can be zero. The public record capacity is 2q.

| Result | Guarantee | Scope |
| --- | --- | --- |
| [Join.Frame.corresponds and Join.Frame.seeded_basis](JoinFrameVerified.lean) | Correspondence and seeded basis checks from a single binary printer for the entire controller and mixed body. | The decoder takes the same 25 local operations in both modes. |
| [Join.Frame.budget and Join.Frame.uniform](JoinFrameBudget.lean) | Time and peak storage, including printing, per-prefix retention, primitive costs and amplified execution. | Polynomial for polynomial implementation allowances and draw counts, at fixed profile. |
| [Join.all_ideal and Join.all_seeded](JointBody.lean) | Every live input column receives the entire source tick, including any superposition of outputs. | Mixed program on the padded register. |
| [Join.Body.superposition](JoinBody.lean) and [Join.seeded_agrees](JointBody.lean) | Arbitrary amplitudes on live labels, with pointwise agreement at the tape induced by each coefficient vector. | The vector can mix different instructions and histories. |
| [Join.checked](JointVerified.lean) | Halting, parsing, both execution equations and query counts from one printed stream. | The parser also takes the 25 public unitary blocks. |
| [Join.corresponds and Join.seeded_basis](JointVerified.lean) | The original `MatrixOracle.Monitor.Corresponds` predicate for the assembled monitor and the seeded basis checks for all controller phases. | The outer controller uses the padded placement and the mixed body. |
| [Reserve.recover](ReserveBody.lean) | Restricting to the zero prefix gives exactly the original output amplitudes. The output has no mass outside that subspace. | Applies to any implementation of the padded body equation. |
| [Join.Slot.verified](SlotVerified.lean) | A single ordinary elementary listing with exact parsing, logical execution and seeded execution. | Conditional on 25 printed gate lists and their local refinement proofs. |
| [Reserve.executes_iff](ReserveBody.lean) | Equivalence between the original `Machine.ExecutesBody` and the two padded equations for a lifted original engine. | Requires an engine at the original width. |

## Why the pieces compose

Let L map a label to the entire loaded register, including the zeroed
prefix. For every ready pass and tick i below 4q the combined unitary V
satisfies

    V (sumState L v) = sumState L (tick.eval v)

whenever v is supported on live labels. This equality includes the history,
instruction word, address buses, detector, bank and scratch. It implies
cleanup also on the image under the adjoint.

The selection stage fixes every input whose instruction is different.
A selection produces a label with the same loaded instruction and unchanged
occupancy. The guard in [Join.body_iff](JoinAction.lean) therefore applies
to that output even if liveness at the old tick has changed. This avoids
assuming that the next instruction is uniform across a superposition.

[OpcodeLive.column](OpcodeLiveColumn.lean) reduces the actual source step to
an action at the public record capacity. [OpcodeLive.Cells](OpcodeLiveCells.lean)
only compares matrix entries on canonical encodings with occupancy at most
4q+1. The support bound, faithful placement and preservation of norm exclude
other output amplitudes. [OpcodeLive.prefix_correct](OpcodeLiveCorrect.lean)
then discharges both the guard and every remaining column for a realization
of `Free.prefixGate`.

| Decoded actions | Treatment |
| --- | --- |
| `.select` | The complete physical selection implements the history swap. The rest fixes it. |
| `.gate`, `.expand`, `.observe` | Work and header gates, expansion, and recording an observation. |
| `.digest`, `.lanePost` | Masked hash and the held sparse slot followed by the final hash. |
| `.response`, `.saveReply`, `.restore` | The chosen reply, its history update and the endpoint transposition. |
| Idle, `.launch`, `.lanePre`, `.requestPre` | Identity at this decoded step. The surrounding passes and detectors handle the associated tests. |

[JointBus](JointBus.lean) implements a typed lookup using a reversible
change of placement, an actual raw query, a local recoding of its reply,
a second query to clear the port and a return to the original placement.
The private-bus proof uses a valid encoded address and the idle header.
[JointCompile](JointCompile.lean) handles sequences and inverses.
The placement and recoding unitaries are independent of the hidden tables.
Their extensions away from the encoded states are mathematical operations.
There is no elementary synthesis claim for those extensions.

## Printing and cost of one instruction

[Join.printed](JoinPrint.lean) prints a 73-bit control header followed by
the full selection listing. The header describes query order and positions
of local blocks. The decoder executes selection first. Each of its 25
local blocks is the ordered composition of the fixed operations between
queries, as proved by [Join.Item.eval_weave](JoinNormalize.lean).
The header alone cannot recover those local operations.

Write M = 4q+2, e = `Figure5LimitedEncoding.bits p` and s = 8 seedSEBytes.
For t private draws define

    H(t) = 4t(6e³ + 2e² + 3e) + e
    F = Coherent.Synth.blocks(p,w,q) + WidePort.Sparse.Held.moves(q,s,f,z) + 4

Here f and z are the field and salt bit lengths. F bounds the number of
original local operations. The typed front has two shared and ten private
lookups. The conversion adds 36 local operations and 24 raw queries.
No sparse selection scan is repeated by this front.

| Cost | Bound or exact count |
| --- | --- |
| Private calls per logical tick | 4u + 20 |
| Shared calls per seeded tick | 4M + 4 |
| Remaining private calls per seeded tick | 0 |
| Unmerged suffix length | At most F + 60 |
| Printer states plus time | 148 + Flat.clock |
| Printed output bits | At most 73 + Flat.binaryCap |
| Extra execution charge | (F + 36)y + 20H(t) + 4(6s + 1) |

Here y pays for a single unmerged fixed unitary. [Join.budget](JointBudget.lean)
adds the printer charge, private setup, `Flat.runTime + 1` and the extra
execution charge. Its space bound adds printer memory, a retained output,
`Route.registerCap`, `Collect.reserve` and a separate allowance for local
implementations. [Join.uniform](JointBudget.lean) proves polynomial growth
for polynomial t, y and that allowance. The controller layout does not
allocate another register for each tick.

## One stream for all five controller components

[Join.Frame.script](JoinFramePrint.lean) writes the clock, signal wire,
initialization and boot phase, then the before, test and oracle phases
for each probe, followed by the terminal detector. Each tick has two
framed selector lists. Each phase has 4q such pairs. The printer emits
the reusable body once at the end.

[Join.Frame.read_ok](JoinFrameParse.lean) proves that reading this prefix
recovers the exact outer panel and leaves any suffix untouched.
[Join.Frame.parsed](JoinFrameDecode.lean) decodes the suffix with the
25 local operations and installs the controller gates at their shifted
addresses. The result is exactly the typed schedule for every execution
mode. The binary output is independent of both hidden tables and the
private coefficients.

Write A for the controller script time and B for the body script time.
The combined printer runs for P = 4(A + B) steps. If it has S states,
the extra time charged by [Join.Frame.budget](JoinFrameBudget.lean) is
S + P. The extra space charge is `MarkPrint.memory j packetLength (S+P) + P`,
including the output retained alongside every intermediate configuration.
These charges are added to the monitor budget below, conservatively retaining
the original body printing allowance. Execution of a separate parser and
construction of local implementations require their own allowances.

[Join.Frame.Elementary.verified](JoinFrameSlots.lean) gives the parallel
construction when the 25 component printers and their refinement proofs
are available. Its decoder only needs the register widths and binary
stream. It recovers the panel and a reusable list of elementary gates.

## Full monitor

There are V = (1+8q)4q visits per compiled pass. The private and shared
counts in [Join.Frame.pass_queries](JoinFrameVerified.lean) are respectively

    V(4u + 20) + (8q + 2)(2u + 1)
    V(4M + 4).

At q = 0 only the terminal detector contributes. A draw with index i
uses 2i+1 passes. The private tape and coefficients are shared across a
trial.

[JointPass](JointPass.lean) bounds a phase by
`4q(Flat.gates + 75 + overhead + 2) + 1` leaves. The 75 includes the
selection terminator and the 25 normalized local operations, 24 raw
queries and their program terminators. The block bound r adds
`portWidth + 1` and `Detector.size + 1`. The conservative execution
account in [JointRun](JointRun.lean) permits (16q+3)r calls of each kind,
(16q+3)r + 4q+4 local operations and a register of at most
`registerCap + ceil(log₂(4q+2))` bits before auxiliary storage.
The local rate covers the entire largest merged layer. The account
charges setup counters, matrix registration, packet storage, the body
printer, private arithmetic, sparse routines, shared access, inverse
passes and amplification. It takes explicit allowances for the remaining
generation work and implementation storage. These are tariff-model
bounds. They do not establish the missing local gate counts.

## Remaining physical obligation

The original engine's work register has `placeWidth + 1` bits. The new
one has `Route.width + 1`, which includes `dataBits p u + pool p u`
extra bits. Zero-recovery gives an amplitude theorem. It does not make an
instruction addressed to an extra bit legal on a narrower register.

[Slot.Refines](SlotVerified.lean) asks for the action of each local block
only on states reaching that point, including entangled states. The
[slot printer](SlotScript.lean) and [cost proof](SlotBudget.lean) then
use ordinary gate lists. One can also bypass the particular decomposition
by proving `OpcodeLive.Cells` directly for a printed suffix. To obtain the
original `Machine.ExecutesBody`, an elementary implementation must also
fit its original placement or supply a verified translation back to it.
