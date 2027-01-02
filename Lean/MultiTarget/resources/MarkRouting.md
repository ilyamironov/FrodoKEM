# Reversible slot marking on the common register

[RouteVerified.lean](RouteVerified.lean) contains the main theorems
`Route.verified` and `Route.uniform`. Here `Route` abbreviates
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route`.
The implementation is in `Lean/MultiTarget/resources/`.

For every public slot i, the printed gate list maps the packed board x with
a clean workspace to the packed board `Mark.step a j z i x` with the same
clean workspace. The only bit that can change is the existing slot flag.
Its new value is its old value XOR `SelectScan.flags`. The circuit makes
zero oracle calls. Running the same list a second time restores the input.

The proof covers every typed board, including arbitrary old flags, empty
slots, inconsistent digests or expansion replies and malformed user
selectors. The family has u users, time bound q and source width w.
There are M = 4q + 2 slots. The existing source decoder uses positive user
and challenge counts. There is no additional lower bound on q or w.

## Register and routing

The board encoding is `Route.label x = Route.pad (SelectScan.packed x)`,
with the family, size and packet arguments suppressed. It is independent
of i. Padding adds a zero prefix to the work wires. It preserves the header
and address buses and translates each old work position by a fixed offset.
[RouteLift.lean](RouteLift.lean) also proves the translation for arbitrary
existing gate lists, preserving both semantics, length, charge and queries.

1. **Load.** One sweep XORs each marker operand into a dedicated bit.
   [RouteBoard.lean](RouteBoard.lean) identifies the opcode, user, latch,
   digest bank, sparse slot and expansion reply wires through the packed
   encoding. It proves that no input wire aliases the target.
   [RoutePacket.lean](RoutePacket.lean) reads public key and matrix bits
   and the fallback body and salt from `serial true z`.
   [RouteDecode.lean](RouteDecode.lean) and [RouteFirst.lean](RouteFirst.lean)
   implement the source decoder, including the first set user bit and
   the default user zero when all bits are clear.
   [RouteFormula.lean](RouteFormula.lean) proves every resulting bit
   agrees with `Mark.laneData`.
2. **Mark.** [RouteCircuit.lean](RouteCircuit.lean) places the original
   [marker formula](Mark.md) on those operands with the actual slot flag
   as its target. It reuses the routing scratch for arithmetic and reverses
   that arithmetic after toggling the flag.
3. **Unload.** [RouteAction.lean](RouteAction.lean) proves that the new
   board gives exactly the same operand values. A second load therefore
   clears every operand. [RouteCorrect.lean](RouteCorrect.lean) proves
   the logical and seeded basis columns, agreement on encoded states,
   restoration and the exact output wire. All gates are X, CNOT or Toffoli.

[RouteRow.lean](RouteRow.lean) proves `row_correct` for a row and
`gather_correct` for the full sparse traversal in both modes. Each row
performs the seed transfer, runs the lifted expansion query, executes
the routed marker, then undoes the query and the transfer. The proof
uses the actual expansion gate list. This version uses a reversible seed transfer macro.
The [elementary seed transfer](Feed.md) replaces it in a separate flat
traversal with a combined binary printer.

## Uniform generation

[RoutePrint.lean](RoutePrint.lean) prints the flat binary instruction
stream using public counters and packet bits. It never reads the live
register, private tape or oracle table. The same script works inside a
loop. [RouteSingle.lean](RouteSingle.lean) proves halting, exact binary
output, parsing and bounds for a uniformly selected slot. For any valid
fixed index, `atSlot_printed` recovers that slot's exact list.

The closed printer also lists all M markers in increasing slot order.
[RouteInvoice.lean](RouteInvoice.lean) checks the complete listing and
charges printing and executing every marker. This listing isolates the
marker cost. The row theorem separately checks the interleaving with
expansion queries and seed transfers.

## Explicit bounds

Fix the Frodo profile p. Write D for `placeWidth a sz j` before padding,
and A, E, B for the profile constants `askBound`, `sameBound`, `bodyBound`.
P counts input pins per user. S and H bound the arithmetic formula and
one routing formula. O is the clean prefix length. W + 1 is the new work
width. [RouteMarkCost.lean](RouteMarkCost.lean) proves the following caps.

    P = 1 + 2(2 + 8 secBytes + 8 saltBytes) + 16 secBytes
        + (n + 8)² d + 64 b + 16(16 n + 64)
    S = u(A + 1) + u(E + B + u(E + 2) + 4) + 1
    H = 12u + 285
    O = uP + 3(S + H) + 2
    W = D + O
    G = 78(2S + 1) + 2uP · 78(2H + 1)
    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = G · (3 + 2(3W + 3)(23 + 2 portWidth(p)))

G bounds elementary gates per marker including both sweeps. The charge
equals the actual gate count at every query price. Q covers the whole
physical register. L bounds bits of printed code including addresses.
At fixed p the gate and additional work bounds are quadratic in u.
One traversal uses at most MG marker gates and ML listing bits. It reuses
the same O work bits at every slot. The address length and printer costs
also depend on the common layout, including w and q.

[RouteClock.lean](RouteClock.lean) defines the printer bound R. Let s and k
be the state count and time of the public slot counter. Let F and C be
the states plus time for one load script and the arithmetic script at
reserve 2k + 2. Then R = `AddressWire.Print.loopFee s k 0 (2*F+C)`.
The loop charge includes control, iteration and cleanup. See
[AddressPrintCost.lean](AddressPrintCost.lean) and
[PackedPrintCost.lean](PackedPrintCost.lean). With family index j and
public packet length b₀, the verified bounds are

    time ≤ R + M(G + 1)
    printer space ≤ (R + 1) + 3(j + b₀ + 3 + 2R) + (symbolWidth(Bool) + 1)R
    simultaneous space ≤ printer space cap + ML + Q

Time charges finite control, clock, gates and one terminal identity per
marker. Parsing certifies the output. The time bound excludes a separate
parser run. Space includes the entire output even while the printer runs.
For one slot use M = 1 and the single script's meter at reserve zero.
`single_poly` and `uniform` establish polynomial bounds in the family
index, including twice the full marker time for two visits.

[RouteExamples.lean](RouteExamples.lean) checks all three standard SHAKE
profiles. For Frodo640 the cap is

    G = 24203431668 u² + 4357048004333667895942833540072 u + 234.

At u = 1 this is approximately 4.36 × 10³⁰ gates. The arithmetic formula
tree repeats subexpressions. This conservative upper bound establishes
polynomial growth and has limited value as a practical cost estimate.

## Scope and rechecking

The original [selection program](SelectInstruction.md) remains the macro
specification. The new row and traversal use the padded register. The [preparation printer](Spread.md) combines the
[digest pass](Collect.md), [traversal](Feed.md) and first-flag address
write. The [complete printer](FlatSelect.md) now places the guarded
history sweep between preparation and cleanup. The full adaptive
[monitor](BodyPrinters.md) still needs its `ExecutesBody` proof.

Recheck with the pinned dependencies from the repository root using
`sh Lean/MultiTarget/check.sh --resources`.
