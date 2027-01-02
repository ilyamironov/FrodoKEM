# Adaptive assembly at the original register width

The later [post-lane construction](LanePost.md) supplies one of the seven
engines in this interface and reduces the remaining obligations to six.

**Two operations are complete in this construction.** The same uniform gate printer implements
`.select` and a second printer implements `.saveReply`. Both use
`AddressWire.Instr` on `placeWidth a sz j + 1` work bits, with the existing
header and buses. The composition theorem for the full language,
`Low.Save.executes`, still requires seven uniformly printed engines and
proofs about their actions. It does not give an unconditional
`Machine.ExecutesBody` witness.

The namespace prefix for `Low` is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark`.
Fix a Frodo profile, an admitted uniform source family and the public size
generators. Write u for the number of users, c for challenge capacity,
q for the source clock and w for the source work width. The family requires
u and c to be positive. Both q and w can be zero.

## What the printer implements

| Case | Status and theorem | Files |
| --- | --- | --- |
| `.select` | `Low.verified` and `Low.parsed_correct` prove logical and seeded execution, identity off the instruction, and reversible cleanup. | [Listing](LowSelection.lean), [original width](LowOriginal.lean), [verification](LowVerified.lean) |
| `.saveReply` | `Low.Save.verified` proves an elementary history transposition with its own tag and clock controls, including the inactive case. | [Circuit](LowSaveCode.lean), [state change](LowSaveMove.lean), [printer](LowSavePrint.lean), [verification](LowSaveVerified.lean) |
| Idle, `.launch`, `.lanePre`, `.requestPre`, and the suffix after `.select` | `Low.idle` establishes the identity required of the suffix. | [Canonical cells](LowCells.lean) |
| `.gate`, `.expand`, `.digest`, `.lanePost`, `.observe`, `.response`, `.restore` | The scheduled guards and their inverses are implemented. The seven active engines remain parameters. | [Tag reader](LowEnable.lean), [switch](LowSwitch.lean), [assembly](LowSaveBody.lean) |

The selector presents public keys and collects their digests. For each
sparse slot it routes the seed, queries expansion, marks the slot and erases
the intermediate values. It spreads the first flagged address, transposes
the corresponding history row and undoes the preparation. The first matching
digest owner matters even when users have identical digests. The proof
works for every logical tape and, independently, for every coefficient
vector at the tape it induces. Equality on live input columns extends by
linearity to superpositions. The proof uses a padded embedding for comparison
with the earlier semantics. The actual list never addresses that padding.

The reply writer reads the field already on the register. It uses tag 18
and each one-hot clock wire to control a swap between the blank entry and
the encoded reply. A third entry stays fixed. A blank reply makes the swap
trivial. An out-of-range clock selects no row. The visible data are unchanged
and temporary wires return to zero. [LowSaveEffect.lean](LowSaveEffect.lean)
proves the corresponding history equation. [LowSaveVerified.lean](LowSaveVerified.lean)
uses its involution to identify the columns of the source operation.

## Why the selector fits

The previous marker allocated a work bit pool proportional to its expanded
formula size. For standard Frodo-640 SHAKE with u = c = 1, w = 32, q = 64,
the pool alone calls for 83,789,384,698,724,382,603,211,434,806 bits while
the original work width is below 10²⁴. [AdaptiveWidthCheck.lean](AdaptiveWidthCheck.lean)
proves this allocation cannot fit and checks the new reserve of 6,784,586
bits for the same profile and user count.

[LowExpr.lean](LowExpr.lean) evaluates Boolean expressions depth first,
uncomputing child values so that only four temporary bits per level are
needed. [LowHeightBound.lean](LowHeightBound.lean) bounds the three test
depths by 1,542, 513 and 11,238. Three bits per user summarize the results.
The last decision has at most 2u² + 5u + 1 nodes. With P = `pinCount p`,
[Low.fits](LowLayout.lean) proves that the following reserve fits *inside*
the existing selector bank for all admitted sizes.

    3u + uP + 4·50000 + 3·10000·(u+1)² + 2

The tradeoff is recomputation. [Low.marker_explicit](LowMarkCost.lean)
gives the following upper bound on the number of gates for one complete
marker, including the operand transfers. Here C = 74·7^11238.

    (312 + 3744P)u² + (780 + 6C + 89076P)u + 234

This is polynomial for a fixed profile. Its enormous constant makes the
construction unsuitable for practical execution.

## Cost model

All costs use the project's shared-oracle model. Let t be the private
coefficient parameter, B = `Physical.entryWidth p w`, G = `BitRecord.gateBound B`
and R = 4q + 2. The following formulas use the definitions from
[LowInvoice.lean](LowInvoice.lean), [LowInvoiceRows.lean](LowInvoiceRows.lean)
and [CollectAsk.lean](CollectAsk.lean).

    fetch = 2·(Present.gates p + askCharge p t) + 8·p.secBytes
    row   = 2·(Feed.gates p + sharedWires p + 6·8·p.seedSEBytes) + markerBound p u
    runTime = 2·(u·fetch + R·row + R·(addressWidth p + 9)) + 18q·G

The selector uses 4u logical private calls and 4R = 16q + 8 shared queries.
The seeded listing pays for the reversible evaluations locally and makes
zero private calls. Its shared count is unchanged. These counts apply to
selection alone. The reply writer uses at most 18q·G elementary gates and
no oracle calls.

[LowBudget.lean](LowBudget.lean) proves the following selection bounds,
including printer state count and clock, setup, the terminal identity,
the binary output, the register, coefficient storage, the basis and
reversible Horner scratch.

    time  ≤ clock + Shadow.setup p t + runTime + 1
    space ≤ MarkPrint.memory j packetLength clock + binaryCap
            + laneQubits p (placeWidth a sz j) 0 + Route.Collect.reserve p t

The bounds are polynomial for polynomial t. The standalone theorem takes
t = 4u. The complete monitor derives a separate coefficient budget from
the public window and printer clock.

[Low.Save.charge and Low.Save.counts](LowSaveInvoice.lean) add the costs
of the seven supplied lists to those of selection and reply saving.
Computing and clearing the seven guards adds exactly 28 CNOTs. The separate
eight-guard construction in [LowWrapper.lean](LowWrapper.lean) costs 30.
The reply writer's controls are already paid for inside its own listing.
All seven lists run on the public schedule, including when a branch is inactive.

[LowInvoiceBody.lean](LowInvoiceBody.lean) proves uniform emission, exact
binary parsing and a paid parser bound. Every encoded instruction has at
least two bits, so the suffix length is at most half its actual printer
clock. Multiplying that bound by `AddressWire.rate p t` covers the primitive
charges. [LowMajorant.lean](LowMajorant.lean) defines M as the sum of
public dimensions, probe count, draw window, generator clocks and state
counts, including those of the supplied engines through the actual printer.
For polynomial 2^ℓ, `Low.Save.costs` proves polynomial bounds of 6516·M⁷
time and 1004·M⁵ space. [Machine.certified](LowCertified.lean) connects
the body theorem to the complete printed monitor, including parsing,
setup, sampling, replay and primitive charges.

## Remaining proof obligations

[LowSaveBody.lean](LowSaveBody.lean) takes
`piece : Low.Save.Remaining → Machine.Engine a sz`. Each engine includes
its uniform binary printer. To apply `Low.Save.executes` or
`Low.Save.corresponds`, supply `Low.ImplementsEnabled` for each of those
seven engines.

- With the flag set, prove the source matrix entries between canonical
  labels at public depth 2q, with both occupancies at most 4q + 1.
- With the flag clear, prove exact identity on the corresponding encoded
  inputs. This includes the buses, borrowed wires, history and phase.
- Prove both statements on arbitrary logical tapes and on every seeded
  realization. For a list without a raw private query,
  `Low.controlled_without_queryH` transfers the logical proof.

[LowGuard.lean](LowGuard.lean) composes inactive operations before an
active block by their input columns and those after it by their output
rows. This avoids an extra assumption on intermediate occupancy. The
[earlier padded proof](AdaptiveAssembly.md) uses public local unitaries.
Those unitaries do not supply the seven missing elementary lists.
