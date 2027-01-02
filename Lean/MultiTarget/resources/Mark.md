# Elementary marking of one sparse slot

Start with [MarkVerified.lean](MarkVerified.lean). The entry point is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.verified`.
It connects a printed list of elementary gates to the reversible action of
`SelectScan.mark` on every typed input to a slot. Theorems `restore`, `budget`
and `uniform` cover the inverse and the costs.

The same `Mark.emit p u` works at every slot of every source width w and
clock q. There are 4q + 2 slots, including two when q = 0. The list is
defined for all natural u. The adaptive specification retains its existing
positive user and challenge counts, since it indexes those sets.

## Register contract

[MarkPins.lean](MarkPins.lean) specifies the input wires for each user.
They carry the requested-user bit, stored and requested tags, user and row
digests, public matrix A, public key matrix B, ciphertext B′ and C, message
chunks and the raw 16-bit words of the expansion reply. Shared fields have
a view in each user block. The circuit takes a clean scratch region and a
target bit b that may hold either value.

The target becomes b XOR hit. A hit requires both conditions below.

1. The requested user's tag matches the row, including both status bits,
   digest and salt.
2. Among users whose digest matches the row, the first one in index order
   gives the requested ciphertext under re-encryption with the row message
   and expansion reply.

For example, if two users share a digest and the second makes the request,
the first user's A and B determine the comparison. A later match cannot
rescue a failed comparison for the first owner. Empty and inactive rows
leave the target unchanged.

The circuit computes samples, modular products, carries and equality tests
from bits. It compares both B′ = X A + E and C = X B + F + Encode(message).
It then XORs the result into b and reverses its computation. Every other
wire is restored, including all scratch, the address buses and the header.
The surrounding scan supplies the expansion reply. The marker itself makes
zero oracle calls.

| Result | What Lean checks |
| --- | --- |
| [MarkPredicate.lean](MarkPredicate.lean), [MarkCompare.lean](MarkCompare.lean) | The first-owner rule and both matrix comparisons agree with the typed specification. |
| [MarkCircuit.lean](MarkCircuit.lean) | `correct` agrees with `SynthScan.test` for arbitrary operands. `moves` and `twice` give the two clean endpoints. |
| [MarkAlphabet.lean](MarkAlphabet.lean) | Every operation is X, CNOT or Toffoli. All wires within a gate are distinct. |
| [MarkSlot.lean](MarkSlot.lean) | `slot_hit` agrees with `SelectScan.flags`. `column` gives the entire logical and seeded basis columns for every slot, bank, stack, reply and old flag. |
| [MarkUniform.lean](MarkUniform.lean), [MarkInvoice.lean](MarkInvoice.lean) | A uniform machine halts with the binary gate list. The parser recovers the exact list. At a fixed public size the output is independent of packet contents. |

**Integration boundary.** [MarkBridge.lean](MarkBridge.lean) relates two
injective encodings by their common typed action. In `Mark.encode` the
selected flag lives on the target wire. Its old position in the retained
board is cleared. The inputs come from the decoded operand, packet, digest
bank, sparse row and reply. The theorem requires no promise of consistent
digests or replies. It specifies the operand layout at entry and exit.

[Common-register routing](MarkRouting.md) now supplies those operands
reversibly from the packed selection board and the serialized public packet.
It writes the flag in place, clears the operand copies and proves both
execution modes for one row and the full sparse traversal. The bounds
below describe the standalone layout. The routing bounds include both
sweeps and the entire padded register.

## Explicit bounds

Fix a Frodo profile p. Let A, D and B denote `askBound`, `sameBound` and
`bodyBound` in [MarkProfileSize.lean](MarkProfileSize.lean), and P denote
`pinCount` in [MarkPinCount.lean](MarkPinCount.lean). Here A and B are
size bounds. For example, D = 16 · secBytes + 1. The arithmetic bounds
include the 16-bit sampling tree, b-bit message encoding and balanced dot
products. [MarkBudget.lean](MarkBudget.lean) gives the following caps.

    S = u(A + 1) + u(D + B + u(D + 2) + 4) + 1
    G = 78(2S + 1)
    W = uP + 3S + 2
    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = G · (3 + 2(3W + 3)(23 + 2 · portWidth(p)))

Each of the list length and elementary charge is at most G, for every
private-query price. Scratch uses at most 3S + 2 bits. Q includes all
marker inputs, scratch, target, header and buses. L bounds the binary
listing including wire addresses. For fixed p, G and Q are quadratic in
u and L is at most quartic.

[MarkConcrete.lean](MarkConcrete.lean) proves the closed polynomial

    G = 156(D + 2)u² + 156(A + D + B + 5)u + 234.

For standard Frodo640 with SHAKE this is
`40404 u² + 4357048004333667895366994522916 u + 234`. At u = 1 the upper
bound is about 4.36 × 10³⁰ gates. The formula tree repeats arithmetic
subexpressions. This conservative bound has limited value for estimating
practical costs. The file also checks standard Frodo976 and Frodo1344.

## Printing and simultaneous space

Let j be the family index and b₀ the public packet length in bits.
`R = Mark.Uniform.packetClock p (Mark.test p) sz j` bounds the printer's
finite control size plus its clock. [MarkPrintBinary.lean](MarkPrintBinary.lean)
computes R as `loopFee s k 0 m`, using the gate counter's states s and
time k, and the single-record printer's states plus time m at stack reserve
2k + 2. [MarkReader.lean](MarkReader.lean) builds these readers from
loops over the public user count. The printer never reads a quantum wire.

    time per print and execution ≤ R + G + 1
    printer space at any prefix ≤ (R + 1) + 3(j + b₀ + 3 + 2R) + (symbolWidth(Bool) + 1)R
    total space ≤ printer space cap + L + Q + laneQubits(p, placeWidth(a,sz,j), 0)

The final term charges the entire retained scan board. The extra unit
in time pays for the terminal identity. Parsing is a correctness check.
No separate cost for running a parser is included. Charging a fresh print
for each forward and inverse visit gives 2(4q + 2)(R + G + 1) for the
marker portion of the scans. `Mark.uniform` proves polynomial growth in
the family index under the existing uniform source and size hypotheses.

Recheck from the repository root with `sh Lean/MultiTarget/check.sh --resources`.
