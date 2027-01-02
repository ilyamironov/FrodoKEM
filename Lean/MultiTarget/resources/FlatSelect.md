# A printed physical circuit for adaptive selection

[Flat.verified](FlatVerified.lean) ties one binary output to the
`.select` source step on the padded common register. It proves halting,
exact parsing, logical and seeded correctness, reversible cleanup, query
counts and resource bounds. [Flat.uniform](FlatBudget.lean) proves polynomial
growth. The namespace is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat`.
File references are relative to `Lean/MultiTarget/resources/`.

At family index j, write u for the number of users, q for the source clock
and w for its work width. The public decoder requires positive user and
challenge counts. There is no extra lower bound on q or w. The profile p
is fixed, as in the other physical printers.

## Semantics

Let L load a live source label into the detector, with the marker workspace
prepended and clear. At a ready pass and tick i < 4q, let P project onto
the labels whose loaded instruction decodes as a selection. The verified
action on a vector v supported on live labels is

    V (sumState L v) = sumState L (tick.eval (P v) + (I − P) v).

One superposition can contain different opcodes, histories, user choices
and time indices. The circuit advances exactly the selected columns.
Idle and other opcode columns are fixed. The equalities cover the whole
register, including the ports, digest bank and temporary wires.

| Theorem | Guarantee |
| --- | --- |
| [Correct.superposition](FlatLiveColumn.lean) | The equation above, from the active and disabled column obligations. |
| [ideal_correct and seeded_correct](FlatLive.lean) | Correctness for each logical tape and for each private coefficient vector. |
| [clean_ideal and clean_seeded](FlatLive.lean) | An enabled call returns the clean encoding of the updated label. Repeating the list restores the input. |
| [ideal_agrees and compiled_agrees](FlatLiveCompare.lean) | Direct comparison with the reference `SelectScan.program` after padding. |
| [parsed_correct](FlatVerified.lean) | Both execution and cleanup guarantees for the actual list recovered from the output bits. |

Seeded execution agrees pointwise with logical execution at the tape
induced by the coins. This statement alone gives no distributional
guarantee for an undersized seed.

## One list in three parts

[Flat.code](FlatCode.lean) concatenates the following lists.

1. [Preparation](Spread.md) loads the user digests, gathers the sparse
   flags, and XORs the optional address of the first flagged slot into
   the answer.
2. The [guarded sweep](FlatSweep.lean) visits each of the 2q allocated
   history positions. Both the selection opcode and the corresponding
   time bit must be set. The write swaps the blank record with the
   encoded selection and leaves any other old record alone. With no
   matching time position the sweep leaves the history unchanged.
3. Cleanup erases the answer, flags and digests in dependency order.
   [FlatLiveMove.lean](FlatLiveMove.lean) uses preservation of the flags
   and choice across the update to connect the write to this inverse.

The write reuses the existing scratch area. The flag tests whether the
old row is either endpoint of the transposition. A masked XOR exchanges
the endpoints, so the same predicate clears the flag after the update.
This works on nonblank rows. [FlatRecord.lean](FlatRecord.lean) proves
the action using ascending bit indices in the mask layer. The reference
layer permits any order, which would leave the listing unspecified.

## Uniformity

[FlatPrint.lean](FlatPrint.lean) composes the three scripts before
turning them into one finite machine. The printer sees the public packet,
size generators and loop counters. It never inspects the live history,
private coefficients or oracle tables.

[FlatMatch.lean](FlatMatch.lean) emits the variable-length equality test
as two loops around a single constant. [FlatMatchPick.lean](FlatMatchPick.lean)
reads the tags, variable-width padding, optional address and blank reply bits.
[FlatEmit.lean](FlatEmit.lean) and [FlatIndex.lean](FlatIndex.lean) identify
the resulting wire fields with the gates of the ordered record circuit.
[FlatControl.lean](FlatControl.lean) adds the two controls, relocates
the operands past the prepended workspace, and emits the binary sweep.
The out-of-range reader returns an empty list, so a zero clock needs
no fictitious history index.

The old [blank encoding](PhysLayoutCore.lean) uses a fixed, classically
chosen `Field p` value. The new printer uses this same value as a
profile constant. The release audit records its uses, including generated
proof types. This gives uniformity in the family index for fixed p.
The printer inherits the other fixed profile constants of the
[private fetch loop](Collect.md).

## Costs for one call

Put M = 4q + 2, A = `addressWidth p`, and B = `Physical.entryWidth p w`.
The history write adds no oracle calls. The full listing makes exactly
4u logical private calls. Its seeded compilation makes exactly 4M shared
queries. The private calls are evaluated locally and charged separately.

| Part | Occurrences | Length cap per occurrence | Execution charge cap per occurrence |
| --- | ---: | ---: | ---: |
| [Digest pass](Collect.md) | 2 | J | F(t) |
| [Sparse traversal](Feed.md) | 2 | K | C |
| [First-flag address write](Spread.md) | 2 | G | G |
| Guarded history sweep | 1 | D | D |

Here t is the private draw parameter. J and F(t) are `Collect.passLength`
and `Collect.passTime`. K and C are `Feed.scanLength` and `Feed.scanTime`.
These include the primitive costs of the private evaluations and shared
expansion queries. The remaining terms are

    B = 1 + (1 + (frameWidth(p) + (w + 1) + (1 + A)) + 8 secBytes(p))
    G = M(A + 9)
    D = 2q · 9 · 78(11B + 6)
    N = 2(J + K + G) + D
    E(t) = 2(F(t) + C + G) + D

[FlatAtoms.lean](FlatAtoms.lean) proves that each shifted history gate
is X, CNOT or Toffoli with distinct required operands. Its charge equals
its length. [FlatCost.lean](FlatCost.lean) bounds the added controls by
a factor of three each. This reduces the generic factor 225 to 9 for
this block. The history bound is linear in the allocated history bits.
The conservative [routed marker bound](MarkRouting.md) still contributes
to the cost of each sparse traversal.

Let W = `Route.width a sz j`, b be the packet length and R be the sum
of the three script meters at reserve zero. [Flat.clock_exact](FlatBudget.lean)
identifies R with the actual printer state count plus its bounded running
time. Write S(t) for the coefficient and basis setup and U(t) for the
private storage cap from [Collect.md](Collect.md). With e the bit width
`Figure5LimitedEncoding.bits p`, the explicit bounds are

    Q = portWidth(p) + AddressWire.extra(p) + W + 1
    L = 3 + 2(3W + 3)(23 + 2 portWidth(p))
    H(R) = (R + 1) + 3(j + b + 3 + 2R) + (symbolWidth(Bool) + 1)R
    S(t) = 2te + e³ + 1
    U(t) = S(t) + 4t(6e³ + 2e² + 3e) + e

    Listing length ≤ N instructions
    Binary output ≤ NL bits
    Printing and execution time ≤ R + S(t) + E(t) + 1
    Simultaneous space ≤ H(R) + NL + Q + U(t)

The charge includes one terminal identity for the entire list and one
setup. Space includes the full listing and common register at every
printer prefix. Parser correctness is proved separately. The time bound
excludes running a separate parser. The polynomial result holds for any
polynomial t, with `Flat.standalone` specializing it to t = 4u.

## Scope and rechecking

This completes the physical [selection stage](SelectInstruction.md).
The [adaptive assembly](AdaptiveAssembly.md) composes this listing with
the remaining opcodes on the same padded register. Completing the original
[monitor](BodyPrinters.md) still requires printing the remaining local
unitaries as elementary gates and meeting the original register width.

With pinned dependencies installed, recheck from the repository root
using `sh Lean/MultiTarget/check.sh --resources`.
