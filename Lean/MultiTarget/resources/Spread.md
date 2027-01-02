# Elementary first-flag address write

[Spread.verified](SpreadVerified.lean) proves that a printed list of
`AddressWire.Instr` gates implements `SelectScan.spread` on the padded
common register. [Spread.uniform](SpreadBudget.lean) proves polynomial
time and space. [Spread.reach](SpreadReach.lean) connects the complete
preparation list to the live marked state used by the selection proof.

The namespace is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread`.
File references are relative to `Lean/MultiTarget/resources/`. The family
provides u users, clock q and source width w at index j. The public decoder
retains its positive user and challenge counts. The construction imposes
no further restrictions on q or w.

## What the circuit does

Let M = 4q + 2 be the number of slots and B = `addressWidth p` the
address width. The answer has one presence bit and B data bits. The
circuit XORs the encoded optional address of the first flagged slot into
the current answer. With no flags the answer stays unchanged. If the
first flagged slot is empty, it contributes zero and blocks later slots.
The proof permits multiple flags, arbitrary slot contents and an
arbitrary initial answer.

[SpreadLayout.lean](SpreadLayout.lean) identifies the physical answer
wires. [SpreadValue.lean](SpreadValue.lean) shows that the tag is the
occupancy bit and that each encoded data bit equals occupancy AND the
stored address bit. This explains why the circuit must mask a slot's
payload even when a flag has already selected it.

The circuit borrows M + 1 clean prefix bits from the initialized
selector workspace and one reusable enable bit from the routed marker
workspace. [SpreadBorrow.lean](SpreadBorrow.lean) and
[SpreadWires.lean](SpreadWires.lean) verify the positions, disjointness
and initial values. The common register stays the same size.

## Reversible scan

The prefix bit at i records whether an earlier slot was flagged. Each
forward step uses the next clean prefix bit twice.

| Operation at slot i | CNOTs | Toffolis |
| --- | ---: | ---: |
| Compute flag AND the negation of the previous prefix | 1 | 1 |
| Compute selection AND occupancy into the enable bit | 0 | 1 |
| XOR the enable into the tag and copy the address conditionally | 1 | B |
| Clear the enable bit | 0 | 1 |
| XOR the previous prefix into the selection bit, giving the inclusive prefix | 1 | 0 |
| Erase that prefix on the descending pass | 2 | 1 |
| Total per slot | 5 | B + 4 |

[SpreadStage.lean](SpreadStage.lean) verifies a single step.
[SpreadSweep.lean](SpreadSweep.lean) proves the stronger subinterval
invariant. A scan starting with an arbitrary prefix and answer needs
only the subsequent prefix bits clean and returns the prefix array
unchanged. The reverse pass erases the prefixes while preserving the
new answer. Applying the entire list a second time restores the original
answer as well.

[SpreadCorrect.lean](SpreadCorrect.lean) proves the logical and seeded
column identities, cleanup and agreement on superpositions on the
encoded image. `untouched` preserves every work wire outside the answer.
`along` relates the original typed local operation and both executions
to the same semantic action. These results hold for every encoded board,
without the live-state bound needed by the surrounding selection proof.

## Exact cost and uniform printing

[SpreadCircuit.lean](SpreadCircuit.lean) and [SpreadCost.lean](SpreadCost.lean)
give exactly G = M(B + 9) elementary gates, zero private calls and zero
shared queries. The exact charge is G for every private evaluation fee.
[Spread.weighted](SpreadPrice.lean) gives M(5c + (B + 4)t) for CNOT price
c and Toffoli price t, independently of the price of other instructions.

| Standard profile, either generator | Gates per slot | Borrowed bits | Added wires |
| --- | ---: | ---: | ---: |
| Frodo-640 | 521 | M + 2 | 0 |
| Frodo-976 | 777 | M + 2 | 0 |
| Frodo-1344 | 1,033 | M + 2 | 0 |

[SpreadPrint.lean](SpreadPrint.lean) emits the ascending pass using a
public slot counter and the descending pass by reflecting that counter.
It never has to read back the output. At fixed profile and family
index the standalone listing is independent of the packet. The printer
halts and its exact binary output parses back to `Spread.code`.

Let W = `Route.width a sz j`, b the packet length, Q the common register
cap, L the maximum encoded length of one instruction and H(R) the printer
memory bound. R is the sum of the two loop bounds in
[SpreadClock.lean](SpreadClock.lean).

    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = 3 + 2(3W + 3)(23 + 2 portWidth(p))
    H(R) = (R + 1) + 3(j + b + 3 + 2R) + (symbolWidth(Bool) + 1)R

For each loop let s and k be the slot counter's state count and time,
d = 2k + 2, and m the body state count plus its time at reserve d.
The [finite-control bound](PackedPrintCost.lean) gives

    loop = loopStates(s,m) + k + 100(d + 1)
           + k(3000(d + 1) + m) + 1000(d + 1)².

The formal caps for one standalone call are

    Output bits ≤ GL
    Printing and execution time ≤ R + G + 1
    Simultaneous space ≤ H(R) + GL + Q

Time includes the printer states, bounded run and one terminal identity.
Space holds at every printer prefix with the complete output and register
retained. Parsing is certified separately. The time cap excludes running
a separate parser. These are bounds in the repository's cost model.

## Selection preparation and cleanup

[SpreadPrepare.lean](SpreadPrepare.lean) prints the [digest pass](Collect.md),
the [sparse scan](Feed.md) and this address write in that order. The
cleanup printer emits the address write, scan and digest pass, in that
order. Each list makes exactly 2u logical private calls. Seeded execution
evaluates those locally and makes 2M shared queries for the sparse scan.
The standalone address write contributes none of these calls.

[Spread.bridge](SpreadBridge.lean) proves both directions starting from
clear ports, an empty digest bank and arbitrary prior flags and answer.
For the logical execution it allows an arbitrary private tape. For seeded
execution it uses the tape induced by the coins. With matching tapes and
the original live-state condition, [Spread.reach](SpreadReach.lean)
identifies the endpoint of the flat list with the padded reference
`SelectScan.marked` state. The theorem `unprepare_updated` proves that
after the typed history update, the same cleanup list returns to the
clean detector encoding of the updated state.

For the two printers let R′ be the sum of their script meters at reserve
zero. Let t now denote the private draw parameter, J and F(t) the length
and time caps for the digest pass, S(t) its coefficient setup and A(t)
its reusable private workspace, as defined in [Collect.md](Collect.md).
Let K and C be the length and execution caps for the sparse traversal
in [FeedScanCost.lean](FeedScanCost.lean). The caps for **each** direction
in [SpreadPrepareBudget.lean](SpreadPrepareBudget.lean) are

    Output bits ≤ (J + K + G)L
    Time ≤ R′ + S(t) + F(t) + C + G + 1
    Space ≤ H(R′) + (J + K + G)L + Q + A(t)

The theorem `prepare_uniform` proves polynomial growth for any polynomial
choice of t, including a bound for running both directions.

## Remaining scope

All five local operations of [selection](SelectInstruction.md) now have
elementary implementations. The [complete selection stage](FlatSelect.md)
connects these two endpoints with a doubly controlled history sweep on
the padded register. It includes a single printer and resource bounds. The
full adaptive [monitor](BodyPrinters.md) still needs its `ExecutesBody`
proof.

With the pinned dependencies installed, recheck from the repository root
using `sh Lean/MultiTarget/check.sh --resources`.
