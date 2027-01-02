# Elementary public-key presentation

The main theorem is [Present.verified](PresentVerified.lean) in
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present`.
All file references below are relative to `Lean/MultiTarget/resources/`.

For each user i, `Present.code a sz j z i` implements
[SelectScan.present](SelectBank.lean) on the [common register](MarkRouting.md).
It exchanges the clear private address and the address for public key i.
It fixes every other address. The reply register, bank, stack, bus, header,
other work bits and clean prefix are restored or unchanged after one call.
Running the same list twice restores the entire input.

The source family supplies the user count u, source clock q and source width w.
The existing decoder requires positive user and challenge counts. There is no
additional lower bound on q or w. The guarantees apply to every encoded board
with the standard clean prefix, including an arbitrary initial private address
and reply. The family index is j and the Frodo profile p is fixed.

## Circuit

Let B be `Figure5LimitedEncoding.bits p`. Write x for the packed private
address, relative to the clear address. Write δ for the XOR of the encoded
public-key address and the encoded clear address. The two endpoints are
therefore 0 and δ. The [packing proof](PresentLayout.lean) identifies
each address wire. The [swap proof](PresentSwap.lean) uses injectivity to
transport the typed transposition to this representation.

The circuit uses three operations. Every emitted instruction is an X, CNOT
or Toffoli with distinct operands where required.

| Operation | Action | Gates |
| --- | --- | ---: |
| Z | Toggle a flag iff all B address bits are zero | 6B + 3 |
| P | XOR δ into x using X gates | wt(δ) |
| C | XOR δ into x under the flag using CNOT gates | wt(δ) |

[PresentGates.lean](PresentGates.lean) emits **Z P Z C Z P Z** in execution
order. The first Z P Z maps a clean input to

$$
(x \oplus \delta,\;[x=0]\oplus[x=\delta]).
$$

C acts only at the two distinct endpoints. The final Z P Z removes the
flag and restores the original address outside that pair. If δ is zero,
the tests cancel and the whole operation is the identity.
[PresentBits.lean](PresentBits.lean) proves this for all bit strings.
[PresentExchange.lean](PresentExchange.lean) proves that the gates implement
that action on a physical register.

For Z, a forward ladder records whether each prefix is zero. Each rung
uses X, Toffoli, X. A CNOT toggles the flag from the last rung. Reversing
the rungs releases every temporary, and two X gates set and reset the
initial rung. [PresentLadder.lean](PresentLadder.lean) proves cleanup for
either starting flag. [PresentWires.lean](PresentWires.lean) places B + 1
ladder bits in the routed marker's clean operand area and one flag in its
scratch pool. The prefix already fits these B + 2 bits at u = 1.

## Execution and composition

[PresentCorrect.lean](PresentCorrect.lean) proves the logical and seeded
actions, their inverse actions, prepared columns, and agreement with the
typed lift on encoded superpositions. The result makes no assertion about
the action of the elementary circuit on arbitrary dirty workspace.
`Present.no_queries` proves zero calls and zero compiled queries for
presentation itself.

[PresentFetch.lean](PresentFetch.lean) checks the two sides of the digest
copy in both execution modes. `enter_correct` presents the key and runs
the lifted direct query, obtaining its digest on a clear port.
`leave_correct` runs the direct query again to clear the digest and then
clears the address. Each theorem allows an arbitrary bank, so the bank can
change between them. The direct queries belong to these enclosing lists
and are outside the presentation cost below.

## Uniform printing

[PresentPacket.lean](PresentPacket.lean) proves that key bit k of user i
is at offset i · 8 · pkBytes + k in the public packet. The printer supplies
the delimiter and padding and XORs the profile's fixed clear-address bits.
The existing `FreeDetect.clear` uses a classically chosen address. The
uniform machine proof fixes that value with p and permits every possible
coincidence of addresses. It gives no executable recipe for evaluating
Lean's classical choice across profiles.

[PresentPrint.lean](PresentPrint.lean) supplies a composable script at
any loop depth for a public user counter. [PresentSingle.lean](PresentSingle.lean)
provides a single-user machine and verifies exact binary parsing.
[PresentInvoice.lean](PresentInvoice.lean) verifies a separate closed
machine listing one presentation per user in increasing order.
`same_keys` proves equality of the printed lists for packets with equal
public keys. The machine has no access to live wire values, private coins
or oracle tables.

## Explicit costs

[PresentCircuit.lean](PresentCircuit.lean) proves the exact gate count
**24B + 12 + 3 wt(δ)** and the cap G = 27B + 12. Each gate costs one
unit, independently of the primitive price. [PresentCost.lean](PresentCost.lean)
also proves the following caps for either public matrix generator.

| Standard profile | B | Gate cap G | Borrowed bits |
| --- | ---: | ---: | ---: |
| Frodo-640 | 78,273 | 2,113,383 | 78,275 |
| Frodo-976 | 126,721 | 3,421,479 | 126,723 |
| Frodo-1344 | 174,081 | 4,700,199 | 174,083 |

Let W = `Route.width a sz j`, b be the serialized packet length, and R be
the appropriate printer bound. The register cap Q, per-gate binary cap L
and printer memory cap M(R) are

    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = 3 + 2(3W + 3)(23 + 2 portWidth(p))
    M(R) = (R + 1) + 3(j + b + 3 + 2R) + (symbolWidth(Bool) + 1)R.

| Scope | Output bits at most | Printing and execution time at most | Simultaneous space at most |
| --- | ---: | ---: | ---: |
| One public index | GL | R + G + 1 | M(R) + GL + Q |
| One listing of all users | uGL | R + u(G + 1) | M(R) + uGL + Q |

For one index R is the script's state count plus its time at reserve zero.
For the complete listing, [PresentClock.lean](PresentClock.lean) uses the
user counter's state count s and time k, D = 2k + 2, and the body script's
state count plus time m at reserve D. The loop bound is

    R = loopStates(s,m) + k + 100(D + 1)
        + k(3000(D + 1) + m) + 1000(D + 1)².

[PackedPrintCost.lean](PackedPrintCost.lean) defines the finite-control
cost `loopStates`. The bounds include a terminal identity per presentation
and keep the whole output alongside the printer and register at every
printing step. They exclude a separate parser run. The parser's output is
verified. `single_poly`, `all_poly` and `uniform` prove polynomial growth
in j under the existing uniform size assumptions, including the cost of
two presentations per user for one digest pass.

## Remaining scope

The [reference selection program](SelectInstruction.md) still uses typed
macros. The [digest pass](Collect.md) now implements `collect` and
connects the two sides of each fetch. The [preparation printer](Spread.md)
joins this pass with the [sparse traversal](Feed.md) and the address
write. The [complete printer](FlatSelect.md) now places the guarded
history sweep between preparation and cleanup. The full adaptive
[monitor](BodyPrinters.md) still needs its `ExecutesBody` proof.

With pinned dependencies installed, recheck from the repository root
using `sh Lean/MultiTarget/check.sh --resources`.
