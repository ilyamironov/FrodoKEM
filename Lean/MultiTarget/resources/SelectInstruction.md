# Reference semantics of the compact `.select` instruction

Start with [SelectInstruction.lean](SelectInstruction.lean). The main theorem is
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan.verified`.
It identifies the two programs recovered from one public bitstream, proves their
action on all live inputs and their reversible cleanup, and gives exact query counts.

**Scope.** This is a common-register circuit with reversible macro operations.
The private and shared oracle fragments and the guarded history write are lists of
`AddressWire.Instr`. Five local operations are explicit permutations on typed
registers. The printer emits loop tags. The [routed marker](MarkRouting.md)
implements `mark` on a zero extension of this register. The [printed traversal](Feed.md)
also implements `feed` and interleaves both operations with the expansion
queries. The [address transposition](Present.md) implements `present`
on the same register. The [digest pass](Collect.md) implements `collect`
and composes it with both presentations and both private queries per user.
The [first-flag address write](Spread.md) implements `spread`. It
completes the printed preparation and cleanup lists. The [full physical printer](FlatSelect.md)
joins them around the history write on the padded register.

## Inputs and behavior

At index j let u be the user count, q the source clock and w the source width.
These are arbitrary dimensions supplied by the existing adaptive family. The
usual positive user and challenge counts are required. There is no extra lower
bound on q or w. When q is zero there are no live tick indices. The program,
cleanup lemmas, printing and resource estimates still make sense.

For a ready pass and any tick i < 4q, write L for the map from a source label
to the complete common register after the instruction has been loaded. Let V
denote the select stage. On a live label x with a decoded selection,

    V |L(x)⟩ = sumState L (tick.eval |x⟩).

On an idle label or a different opcode the output is exactly |L(x)⟩. Both
equalities include the bus, digest bank, history, selector and all scratch.

The stronger result `Correct.superposition` in [SelectLinear.lean](SelectLinear.lean)
uses the coordinate projection P onto labels with a decoded selection. For any
complex vector v supported on live labels,

    V (sumState L v) = sumState L (tick.eval (P v) + (I − P) v).

The selection can depend on the history. No common opcode across a superposition
is assumed. `seeded_agrees` equates seeded execution to logical execution at the
evaluated tape, for each coefficient vector separately. The result holds for
every seed length and every auxiliary tape passed to the seeded evaluator.
It is a functional identity. It makes no claim that short seeds reproduce the
distribution of an independent random function.

## What the circuit does

1. For each user, present the public key, query the private port, copy the digest
   into its bank entry, repeat the query and restore the port.
2. Visit each of M = 4q + 2 sparse slots, including empty slots. Load its seed,
   query the shared expansion port, toggle a match flag, repeat the query and
   clear the seed. The test uses the cached matrix and the specified digest
   owner, including when different users have the same digest.
3. Use a prefix computation to select the first matching slot. Sweep the 2q
   history entries with the opcode and index controls. At the addressed entry
   exchange the empty encoding and the selected record. All other encodings
   are fixed. An out-of-range index changes no entry.
4. Reverse the prefix computation, the sparse traversal and the digest pass.
   The update preserves the flags, selected value and occupancy needed to
   reverse the preparation on the changed label.

Two different stability arguments matter. The previous paragraph explains
why the scratch clears. The adaptive selector also has to see the same word
when it runs backwards. [SelectLiveCore.lean](SelectLiveCore.lean) uses the
source tick's restriction to a single instruction class and the involution
on that class to prove the complete column identity. [SelectLiveStep.lean](SelectLiveStep.lean)
transfers the result from padded history to the actual source depth.

| Lean result | What it checks |
| --- | --- |
| `SelectLive.canonical` | A live decoded select has the canonical physical encoding and a representable index. |
| `SelectWrite.active`, `SelectWrite.inactive` | The physical sweep writes precisely the addressed entry when enabled and is the identity when disabled. |
| `SelectScan.clean_ideal`, `clean_seeded` | A canonical selection at occupancy at most 4q + 1 gives a clean output. Applying the same circuit again recovers the entire initial register, with no assumption of an empty old entry. |
| `SelectScan.ideal_correct`, `seeded_correct` | The source equality and the complementary identity hold on every live column. |
| `SelectScan.from_printer`, `verified` | The public schedule decodes to the explicit programs used in these proofs. |
| `SelectScan.Price.repriced`, `charged`, `space_le` | Reprice the program's leaves, charge the two scans and bound simultaneous storage. |
| `SelectScan.invoice`, `polynomial` | Combine the schedule printer and the standalone execution budgets. |

Here `SelectWrite` is under `Free.Compact`. The other namespaces are under
`Free.Compact.Machine`. Interpolation of an arbitrary tape into coefficients
is used only to prove `ideal_correct` and `clean_ideal`. The program never
performs that interpolation.

## Exact counts per invocation

| Quantity | Logical | Seeded |
| --- | ---: | ---: |
| Private oracle calls | 4u | 0 |
| Reversible private evaluations | 0 | 4u |
| Shared expansion calls | 16q + 8 | 16q + 8 |
| Lifted local permutations | 6u + 6M + 2 | 6u + 6M + 2 |
| Public tags | 2u + 8q + 7 | 2u + 8q + 7 |
| Schedule bits | 3(2u + 8q + 7) | 3(2u + 8q + 7) |

The schedule uses implicit indices. The two oracle transactions per user
or slot are repeated in reverse after the write. These counts include the
inverse and do not depend on the matches. They apply to the select block
alone, including when the write is disabled. The tag count is separate from
the gate counts of the operations it names.

## Polynomial bounds and their assumptions

[SelectPriceBound.lean](SelectPriceBound.lean) gives the following execution
bound for a fixed profile p. Let t be the coefficient parameter, x the shared
query cost, y the residual charge per lifted permutation, D the placed work
width plus one, and B the width of one history entry. Put A = 6u + 6M + 2.
Then

    time ≤ setup(p,u,t)
         + 4u · (privateWires(p) + queryWork(t,bits(p)))
         + 4M · (sharedWires(p) + 6 · (8 · seedSEBytes) + x)
         + A · y + 4 + 2q · 225 · 78 · (11B + 6) + 1
         + 2 · probeBound(p,u,q,0,1)

    space ≤ AddressWire.space(p,D,t) + bits(p)³ + 1
          + addressBits(p) + scanSpace(p,u,q).

Setup charges filling the public matrix bank and preparing the coefficient bank
and multiplication tensor once. The wire terms account for the placed port
transactions. The probe term pays separately for seed transfers, routed
arithmetic, comparison and selection in both directions. Its shared-query
price is zero because the preceding line already charges those calls.
The record sweep has an elementary length and charge bound
of 2q · 225 · 78 · (11B + 6). The extra one is the terminal identity.

`Price.polynomial` accepts any polynomial t, x and y. For a standalone
invocation `Price.concrete_poly` uses t = 4u, x = 1 and y = D².
[SelectBudget.lean](SelectBudget.lean) adds the public printer's clock,
workspace, schedule bits and loop-index allowance. A larger monitor would
choose t from its own total query budget.

**What y covers.** The five operations are `present`, `collect`, `feed`,
`mark` and `spread`. Their actions and inverses are defined in
[SelectBank.lean](SelectBank.lean) and [SelectRow.lean](SelectRow.lean).
The lift acts as the identity off the encoded register image. The D² charge
is a convention for the remaining local work. Lean does not prove that a
flat implementation of each lift fits D² elementary gates. The budget also
does not cover generation or parsing of a flat elementary listing. The [flat selection theorem](FlatVerified.lean)
uses the gates and printer cost of each actual block. Its [comparison
theorems](FlatLiveCompare.lean) prove the same action on live inputs.

[Route.budget](RouteInvoice.lean) bounds the routed marker, including
its printer, both operand sweeps and the full padded register. The macro
estimate above still uses the original local charge. [Route.gather_correct](RouteRow.lean)
uses the elementary marker and lifted expansion queries. [Feed.scan_verified](FeedComplete.lean)
replaces the seed macro in the traversal and recovers its full instruction
list from the public packet. [Feed.scan_budget](FeedScanBudget.lean)
covers the resulting physical costs. [Present.verified](PresentVerified.lean)
implements the address transposition and [Present.budget](PresentInvoice.lean)
bounds its printer and gates. [Collect.pass_verified](CollectComplete.lean)
recovers the full digest pass from the packet, including the private query
costs and seeded workspace. [Collect.scan_bridge](CollectScan.lean) proves
that this pass composes with the sparse traversal in both directions.
[Spread.verified](SpreadVerified.lean) implements the last local
operation. [Spread.reach](SpreadReach.lean) reaches the same marked
state on every live input and proves cleanup, including a separate lemma
for cleanup after the typed update.

## Rechecking

With the pinned dependencies installed, run `sh Lean/MultiTarget/check.sh --resources`
from the repository root. The resource manifest and axiom audit include all
selection modules. The release statement checker tracks the entry point,
seeded agreement, schedule, write bound and execution charges.
