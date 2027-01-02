# Elementary seed transfer and the printed sparse traversal

The code lives in `Lean/MultiTarget/resources/`. In this note, `Feed`
stands for `Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed`.
The main results are [FeedVerified.lean](FeedVerified.lean) for one transfer
and [FeedComplete.lean](FeedComplete.lean) for the complete traversal.

## Register contract

For every slot i, `Feed.code a sz j i` implements `SynthScan.feed` on the
same padded packed register as the [routed marker](MarkRouting.md).
All slots share one layout. The source family has u users, time q,
width w and M = 4q + 2 sparse slots. The decoder retains its existing
positive user and challenge counts. The proof requires no additional
lower bound on q or w. The two padding slots are included when q = 0.

On the expansion branch the destination seed becomes its old value
XOR the decoded slot seed. The other address branch is unchanged.
Both the slot occupancy bit and the seed presence bit must be set.
Arbitrary payload bits in an empty or inactive slot therefore contribute
zero. The proof allows an arbitrary initial address, expansion reply,
flag vector, digest bank and stack. It requires the usual clean prefix
of the common register.

Two details matter for correctness on these inputs.

* The register stores a bit relative to its initial value. The expansion
  branch starts with tag one, so its packed control is active low.
  [FeedPacked.lean](FeedPacked.lean) proves this polarity and the
  exact update of each destination bit.
* The sparse seed and expansion address enumerate octets in opposite
  orders. [FeedBits.lean](FeedBits.lean) proves the permutation on every
  bit of an arbitrary slot. The printer reverses octet indices when
  choosing wires and preserves bit order within each octet.

## Circuit and cleanup

Let B = 8 · seedSEBytes. [FeedCircuit.lean](FeedCircuit.lean) instantiates
the gate sequence below. The two temporary bits come from the existing
scratch pool. The marker can reuse them immediately after a transfer.

| Stage | Action | Gate count |
| --- | --- | ---: |
| Decode | Flip the packed address tag | 1 X |
| Enable | Compute occupancy AND presence, then AND with the decoded tag | 2 Toffoli |
| Transfer | XOR each correctly ordered source bit into its destination under the enable | B Toffoli |
| Restore | Undo both AND gates and restore the address tag | 2 Toffoli and 1 X |

[FeedGates.lean](FeedGates.lean) and [FeedSweep.lean](FeedSweep.lean)
prove wire separation and the controlled XOR sweep for arbitrary B.
[FeedCorrect.lean](FeedCorrect.lean) proves the logical and seeded basis
columns, agreement on encoded superpositions and equality of all
non-destination wires at the endpoints. The same list restores the
original input on a second application. Neither execution makes a query.

| Standard profile | Seed bits | X | Toffoli | Total per transfer | Total per row for two transfers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Frodo640 | 256 | 2 | 260 | 262 | 524 |
| Frodo976 | 384 | 2 | 388 | 390 | 780 |
| Frodo1344 | 512 | 2 | 516 | 518 | 1,036 |

[FeedCost.lean](FeedCost.lean) checks these per-transfer totals for
either public matrix generator. The general formula also covers
ephemeral profiles.

## A flat traversal

[FeedRow.lean](FeedRow.lean) constructs each row as a single list of
`AddressWire.Instr` operations. It feeds the seed, queries the shared
expansion port, applies the [routed marker](MarkRouting.md), undoes
the query, then feeds the same seed again to clear the address.
The reverse order of slot indices matches the tail-first fold in
`SynthScan.gather`. The same circuit works in the logical and seeded modes.

[FeedGather.lean](FeedGather.lean) proves the row and traversal
specifications. When the expansion port starts idle, the final flags
are the old flags XOR the full hit mask. The port returns to idle.
The remaining register contents are preserved. A second traversal
restores the starting state. [FeedScanCost.lean](FeedScanCost.lean)
proves exactly 2M shared queries and zero private calls per traversal.

## Uniform printing and explicit costs

[FeedPrint.lean](FeedPrint.lean) supplies a binary script for an arbitrary
public slot counter at any enclosing loop depth. [FeedSingle.lean](FeedSingle.lean)
handles a single slot. [FeedInvoice.lean](FeedInvoice.lean) covers the
standalone listing of M transfers and proves packet independence at fixed
family index. [FeedScanPrint.lean](FeedScanPrint.lean) emits the interleaved
traversal, including the two shifted query masks and lookup wiring.
The combined printer can read public packet bits for the marker.
It has no input from live wires, private coins or oracle tables.

Write W = `Route.width a sz j`, Q = `Route.registerCap a sz j`, and let
L bound the binary length of one instruction. F is the exact elementary
charge per transfer. G is the routed marker's gate cap. H bounds the
length of one lifted expansion query. Its weight term counts the set
bits of the initialization mask.

    F = B + 6
    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = 3 + 2(3W + 3)(23 + 2 portWidth(p))
    H = 6 rowBits(p) + 2 keyBits(p) + 1 + 2 OracleKernel.Start.weight(p)
    J = 2(F + H) + G
    C = 2(F + H + 6B) + G

J bounds row length, and C bounds row charge including both expansion
primitives. The transfer portion uses exactly 2MF elementary gates.
No new wires are allocated beyond the register already charged by Q.

[FeedClock.lean](FeedClock.lean) gives the printer cost R for either
outer loop. Let s and k be the state count and time of the slot counter,
and let m be the body script's state count plus its time at reserve
D = 2k + 2. The standalone body prints one transfer. The traversal body
prints a complete row with the reversed public counter. The loop cost
`AddressWire.Print.loopFee s k 0 m` expands to

    R = loopStates(s,m) + k + 100(D + 1)
        + k(3000(D + 1) + m) + 1000(D + 1)².

Here `loopStates` is the explicit finite-control size in
[PackedPrintCost.lean](PackedPrintCost.lean). For a single slot R is
the single script's state count plus time at reserve zero. Let j be
the family index and b₀ the serialized packet length. Put

    P(R) = (R + 1) + 3(j + b₀ + 3 + 2R) + (symbolWidth(Bool) + 1)R.

| Scope | Output bits at most | Printing and execution time at most | Simultaneous space at most |
| --- | ---: | ---: | ---: |
| Single transfer | FL | R + F + 1 | P(R) + FL + Q |
| Standalone list, once per slot | MFL | R + M(F + 1) | P(R) + MFL + Q |
| Complete traversal | MJL | R + MC + 1 | P(R) + MJL + Q |

[FeedScanBudget.lean](FeedScanBudget.lean) includes the complete output
alongside printer space and the register at every prefix of printing.
The execution charge includes one terminal identity for the flat scan.
The proofs check halting, exact output and successful parsing. The time
bounds exclude a separate parser run. Polynomiality holds in the family
index under the existing uniform size assumptions for fixed p, including
two complete traversals. The conservative arithmetic bound G in
[MarkRouting.md](MarkRouting.md) still dominates the full scan.

## Remaining scope

The reference [selection program](SelectInstruction.md) retains its
typed macros. The new sparse traversal implements its seed transfers,
expansion queries and markers as a printed physical list.
[Collect.scan_bridge](CollectScan.lean) connects this list to the
[digest pass](Collect.md) and verifies cleanup. The [first-flag address write](Spread.md)
completes selection preparation. The [complete selection printer](FlatSelect.md)
adds the guarded history write and cleanup. The full adaptive
[monitor](BodyPrinters.md) still needs its `ExecutesBody` proof.

Recheck from the repository root with the pinned dependencies using
`sh Lean/MultiTarget/check.sh --resources`.
