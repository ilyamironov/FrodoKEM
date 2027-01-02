# Elementary digest copy and the complete private fetch loop

The main theorems are [Collect.verified](CollectVerified.lean) and
[Collect.pass_verified](CollectComplete.lean). The namespace is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect`.
File references are relative to `Lean/MultiTarget/resources/`.

## One copy

For user i, `Collect.code a sz j i` XORs the current private reply into
bank row i. The operation works for an arbitrary reply, bank, private
address and source hardware state on the padded common register.
The family supplies u users, source clock q and source width w.
The decoder's positive user and challenge counts are retained.
There is no additional lower bound on q or w.

Write D = 8 · secBytes. Gate k is a CNOT controlled by private reply bit k
and targeting bit k of row i. [CollectLayout.lean](CollectLayout.lean)
identifies these positions in the packed register, including the reply
offset after the private address. [CollectFrame.lean](CollectFrame.lean)
proves preservation outside the chosen row. [CollectCopy.lean](CollectCopy.lean)
verifies the sweep for arbitrary width, distinct targets and controls
disjoint from all targets.

[Collect.cnot_at](CollectComplete.lean) identifies the exact gate at every
index. The wire proof and the program agree without a permutation of the
bits. No gate uses the clean prefix, borrows a temporary or queries an
oracle. A second application undoes the first. For either public matrix
generator the gate counts are exact.

| Standard profile | CNOTs | Additional wires |
| --- | ---: | ---: |
| Frodo-640 | 128 | 0 |
| Frodo-976 | 192 | 0 |
| Frodo-1344 | 256 | 0 |

[CollectCorrect.lean](CollectCorrect.lean) proves both basis-column
identities, cleanup and agreement on encoded superpositions in logical
and seeded execution. [CollectPrint.lean](CollectPrint.lean) takes the
user index from a public counter. The closed printer for all copies has
the same output for all public packets of a given size.
[CollectSingle.lean](CollectSingle.lean) and [CollectInvoice.lean](CollectInvoice.lean)
prove halting, exact output, successful parsing and resource bounds.

## Fetch, load and unload

[CollectFetch.lean](CollectFetch.lean) concatenates the following actual
`AddressWire.Instr` lists for each user in increasing order.

| Step | Effect on the common register |
| --- | --- |
| Present | Swap the clear address with the public-key address. |
| Private query | Fill the clear reply with the digest. |
| Collect | XOR that reply into the user's bank row. |
| Private query | Restore the reply to zero. |
| Present | Restore the clear address. |

[CollectPass.lean](CollectPass.lean) verifies one fetch and then any
duplicate-free user list. The full pass XORs the digest of each public
key into the corresponding row. Distinct users may have equal keys.
The direct port returns to its clear state after each fetch.

[CollectCleanup.lean](CollectCleanup.lean) proves that running the same
pass again with the same tape or coins restores every initial bank.
Starting with the empty bank, the first pass yields exactly `digest z h`
or `digest z (PrivateCoins.eval coin)`. The theorem `pass_along` relates
both forms of the old `SelectScan.fetchAll` and the two flat executions
to one bank action on superpositions with a clear port.

[CollectScan.lean](CollectScan.lean) checks the interface to the
[sparse traversal](Feed.md). The digest pass followed by the scan
computes the updated flags. Executing the scan and then the digest pass
restores the original flags and empty bank. The proof permits arbitrary
initial flags, expansion answer and stack. The scan's idle-port
preconditions are unchanged.

## Gate counts and primitive costs

The profile p is fixed. Let B = `Figure5LimitedEncoding.bits p`, t be the
private tape's draw parameter, and r = `OracleKernel.Start.weight p`
be the number of set bits in the initialization mask. The private query
uses the existing seeded evaluation charge. For one user let P be the
[exact presentation length](Present.md) and δ its address difference.

    P = 24B + 12 + 3 wt(δ) ≤ G = 27B + 12
    H = 6D + 2B + 1 + 2r
    C(t) = 6D + 2B + 2 reversibleGates(basis(p), 2t) + D + 2r

[CollectAsk.lean](CollectAsk.lean) proves H and C(t) are the exact length
and charge of one lifted private query, including wire transfers and both
masks. [CollectFetchCost.lean](CollectFetchCost.lean) proves that each
fetch has exactly 2(P + H) + D instructions and costs 2(P + C(t)) + D.
Thus one pass has the following caps.

    J = u · (2(G + H) + D)
    F(t) = u · (2(G + C(t)) + D)

It makes exactly 2u logical private calls. The seeded compilation evaluates
these locally and makes zero shared queries. The bound still charges both
evaluations per user. A standalone selection with one load and one unload
can take t = 4u. The polynomial theorem also accepts any polynomial t
chosen by the enclosing compiler.

## Printing, time and space

[CollectPassPrint.lean](CollectPassPrint.lean) emits the interleaved pass
from the public packet. The same binary word is parsed for both modes.
As in [presentation](Present.md), the clear address is a fixed profile
constant supplied by the existing classical definition. The uniformity
proof concerns the source family at fixed p.

Let W be `Route.width a sz j`, b the packet length at family index j,
Q the register cap, L the instruction encoding cap, and M(R) the printer
memory bound. S(t) charges setup of the coefficients and the basis.
A(t) includes those bits and reusable Horner scratch space.

    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = 3 + 2(3W + 3)(23 + 2 portWidth(p))
    M(R) = (R + 1) + 3(j + b + 3 + 2R) + (symbolWidth(Bool) + 1)R
    S(t) = 2tB + B³ + 1
    A(t) = S(t) + 4t(6B³ + 2B² + 3B) + B

| Scope | Output bits at most | Printing and execution time at most | Simultaneous space at most |
| --- | ---: | ---: | ---: |
| One copy | DL | R + D + 1 | M(R) + DL + Q |
| Standalone copies, one per user | uDL | R + u(D + 1) | M(R) + uDL + Q |
| Complete digest pass | JL | R + S(t) + F(t) + 1 | M(R) + JL + Q + A(t) |

R is the relevant script's state count plus its bounded run time for
one copy. For either loop, let s and k denote the user counter's state
count and time. Put d = 2k + 2. Let m be the loop body's state count
plus its time at reserve d. The verified printer bound is

    R = loopStates(s,m) + k + 100(d + 1)
        + k(3000(d + 1) + m) + 1000(d + 1)².

The finite-control term is defined in [PackedPrintCost.lean](PackedPrintCost.lean).
[CollectPassBudget.lean](CollectPassBudget.lean) charges one terminal
identity for the flat pass and retains the entire output alongside
the running printer, common register and [private workspace](CollectReserve.lean).
The parser is proved to recover the exact list. A separate parser run
is outside the time bound. These are formal cost-model bounds.
`single_poly`, `uniform`, `pass_uniform` and `selection_poly` prove
polynomial growth, including two complete passes.

## Remaining scope

The reference [selection program](SelectInstruction.md) retains its
typed specification. The [first-flag address write](Spread.md) completes
the five elementary implementations. Preparation and cleanup now have
flat printers. The [combined selection printer](FlatSelect.md) places
the physical history update between them. The full adaptive [monitor](BodyPrinters.md)
still needs its `ExecutesBody` proof.

With pinned dependencies installed, recheck from the repository root
using `sh Lean/MultiTarget/check.sh --resources`.
