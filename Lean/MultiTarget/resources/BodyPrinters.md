# Common-register monitor and its five printers

The full adaptive source language now has a generated monitor satisfying `MatrixOracle.Corresponds` for the original schedule. The schedule still visits the entire oracle domain. Its polynomial bound fixes the Frodo profile.

The compact format avoids that traversal by transferring address bits. Lean verifies the five printers and their common layout for any uniformly printed instruction circuit. An elementary circuit is available for a sublanguage. The [full adaptive assembly](AdaptiveAssembly.md) proves the body equations for unrestricted programs using a padded register and public local unitaries. Its printer emits the selection gates and suffix schedule. The combined printer also emits all five controller components. The unitaries still need their own elementary gate lists.

| Scope | Main theorem | What is still required |
| --- | --- | --- |
| Original token and binary schedules, all source opcodes | `Wide.Restricted.token_bounds`, `polynomial_bound` | No instruction implementation premise. The address bank grows exponentially with the profile. |
| Compact schedule, all source opcodes | `Free.Compact.Machine.full_certificate` | A uniform `Engine` and a proof of `ExecutesBody`. |
| Compact schedule, cursor, latch, challenge and T operations | `Free.Compact.Machine.Data.phase_verified`, `phase_branch` | Only the stated syntactic restriction on the source code, in addition to the common family assumptions. |
| [Mixed compact schedule, all source opcodes](AdaptiveAssembly.md) | `Mark.Route.Join.Frame.parsed`, `corresponds`, `seeded_basis`, `budget` | The 25 local unitaries have explicit definitions and separate cost parameters. The original `Engine` also requires narrower placement. |
| [Flat `.select` stage](FlatSelect.md) | `Mark.Route.Flat.verified`, `uniform`, `ideal_agrees`, `compiled_agrees` | One parsed list implements the [reference selection program](SelectInstruction.md) on live columns and superpositions. Non-selection columns are unchanged. The cost includes printing, private setup, the controlled history sweep and cleanup. |
| Single-slot marker | [`Mark.verified`](Mark.md) | All typed input columns in both modes under the marker encoding, with an elementary gate list, binary printer, cleanup and polynomial bounds. |
| [Routed marker](MarkRouting.md) | `Mark.Route.verified`, `uniform`, `gather_correct` | Both modes on the padded common register. The scan uses the routed gates and lifted expansion queries. The reference version retains the seed transfer macro. |
| [Seed transfer and full sparse traversal](Feed.md) | `Mark.Route.Feed.verified`, `scan_verified`, `scan_uniform` | An interleaved list of elementary gates and expansion queries. Printing, cleanup, query counts, time and space are proved. |
| [Public-key presentation](Present.md) | `Mark.Route.Present.verified`, `uniform`, `enter_correct`, `leave_correct` | The printer uses the public keys. Both sides of the digest copy execute on the common register. |
| [Digest copy and private fetch loop](Collect.md) | `Mark.Route.Collect.verified`, `pass_verified`, `pass_uniform`, `scan_bridge` | The flat digest pass loads the bank before the sparse traversal and unloads it after the flags have been restored. |
| [First flagged address and selection preparation](Spread.md) | `Mark.Route.Spread.verified`, `uniform`, `reach`, `unprepare_updated` | The address write preserves all other wires. Printed preparation reaches the marked state. Its inverse also works after the typed history update. |

Names below are relative to `Frodo.Security.SeedOnly.UniformGate`. All inputs are the original adaptive `Source.Family` with the existing size generators, positive user and challenge counts, and a public packet that includes the registered public matrix cache.

## Original schedule

`Wide.Restricted.indexed` in MonitorLegacy.lean supplies the five scripts to the original schedule printer. MonitorLegacyRows.lean replays source transitions using the emitting letters of the source machine. A source machine with S states emits at most 9S distinct letters, since each of two heads observes one of three symbols. The transition table can be scanned without enumerating candidate ciphertexts. The leaf reader works on branch ranks.

`Wide.Restricted.same_output` compares the emitted binary words and parsed results. `corresponds` proves **MatrixOracle.Corresponds**, and `preservation` gives uniform polynomial time and space for the token and binary schedules at fixed profile whenever the number of draws is polynomial. `bit_limits` includes the actual generator sizes and clocks. MonitorLegacyCost.lean accounts for the matrix rows and primitive calls of the parsed program.

Let u be the user count, P the port width, n the matrix dimension, d the coefficient width, f the security length, s the salt length and e the expansion seed length, all lengths in bits. The private address count is

    D = 2^(128 + 8nd) + 2^(2f + s) + 2^((8n + 64)d + s + f).

A pass pays exactly 2D private and 2·2^(e+1) shared calls. A trial of index i makes 2i+1 passes. Each private call pays for reversible polynomial evaluation at the capacity chosen for the whole trial. The model charges one external call for a shared XOR. Matrix registration costs u·n·(2(128+n)+1). The bounds use the shared-oracle model and exclude a gate implementation of the external oracle itself. The lower bound in `printer_floor` survives the change of dispatcher. For example, the last exponent in D is 78,144 for the standard FrodoKEM-640 profile.

### Explicit bounds for the original schedule

In MonitorLegacyBound.lean and MonitorLegacyBoundToken.lean let M₀ be the maximum of `BitContract.size` and `Streamed.meter`. The first includes the unary index, public data and cache lengths, source width, counters, draw bits and primitive dimensions. The second bounds the state counts and clocks of the user, cap, source-clock, output, width and output-clock machines. For the ordinary and standard amplified windows, the two schedules use at most **910 M₀⁷ time and 480 M₀⁵ space**, including setup.

For the binary schedule, let g₀ be the token clock, ℓ the index length, S₀ = 2^(e+1), and Q₀ the cost of one private evaluation at capacity (2·2^ℓ − 1)(10g₀ + 7). For each i < 2^ℓ, `explicit_bounds` gives

    time ≤ 732 M₀³ + (2i + 1)(2D Q₀ + 2S₀)
    Q₀ ≤ 89 M₀⁵
    2D + 2S₀ ≤ M₀.

The last inequality explains why a short polynomial expression can still be extremely expensive. `polynomial_bound` gives one pair of constants c, k for a fixed family and profile such that c · size^k suffices in place of M₀ at every index.

## Bitwise-address assembly

`Free.Compact.Machine.Engine` in MonitorFive.lean consists of a list of elementary instructions per packet and a depth-zero uniform printer of that list. It receives no phase, tick, probe number, private tape or shared table. The same code appears between the two directions of every selector. There is no assumption supplying the five complete blocks.

| Printed block | Construction |
| --- | --- |
| Boot | Initialize the source header, then execute 4q ticks in boot mode. |
| Before probe j | Execute 4q ticks in pre mode with index j. |
| Test j | Print the detector with index j. |
| After probe j | Execute 4q ticks in post mode with index j. |
| Terminal | Print the detector without a probe index. |

Here q is the source clock. There are 2q probe records. The assembly loop emits an empty body for a request outside the list. At q = 0 the terminal decision remains present. `generated` proves emission and exact recovery by the bitwise parser from the public packet.

`Routing.fits` bounds the source and destination intervals. The work bits for the selector begin after the selector's saved header. History inputs are copied by CNOT. The payload exchanges use three CNOTs per bit and the inverse routing reverses the two operations. The payload order in PublicPlacement.lean uses the very same rank enumeration as the selector destination. The detector occupies the high interval. Its final work bit is the signal, followed by the reserved scratch bit.

`PublicGen.MonitorPrint.detector_bound` accounts for the printer's state count and runtime, including offset arithmetic and the conversion to raw address transfers. `detector_poly` proves polynomial growth with a polynomial bound on the index counters.

The detector proof checks the marked support of a basis input in the common layout. It suffices to use the detector on the clean states supplied by that layout. `Machine.sweep` uses the source liveness invariant to lift tick columns to superpositions. `Machine.basis` then supplies the complete controller proof including the adaptive probes. The gate printer reads neither hidden table.

### A concrete circuit on the common register

`Machine.Data.supports` accepts `.home`, `.target`, `.left`, `.right`, `.user`, `.flipBit _`, `.clear`, `.challenge` and `.t`. These instructions may occur in any order. The source condition quantifies over every generated list at every input index and public-key vector.

For a source with w + 1 work wires, the selector supplies one target bit per wire. For each wire a Toffoli computes the conjunction of that bit and the data bit into a clean scratch bit, a T gate applies the phase, and another Toffoli clears the scratch bit. The engine prints exactly 3(w + 1) gates per tick, with no private or shared calls of its own. The detectors still perform private evaluations.

`Data.executes` discharges the instruction proof for this engine. `Data.phase_verified` proves correspondence and uniform polynomial time and space for ordinary and amplified execution. `Data.phase_calls` and `Data.phase_branch` use exactly (8q + 2)(2u + 1) private calls per pass for the physical test, independently of the packet. `Data.phase_execution` charges this smaller capacity after parsing.

### Remaining obligation for the full language

`Machine.Body` specifies one application of the middle circuit to a basis state with its actual selected instruction loaded. It must yield the encoded superposition for the source tick, ready for the inverse selector. `Machine.body_iff_columns` proves equivalence to correctness of the complete tick on its live inputs when the selector and inverse are implemented faithfully. `Machine.ExecutesBody` requires the logical and seeded versions. `Machine.verified` gives **MatrixOracle.Monitor.Corresponds** and the cost results under that hypothesis.

`Machine.Kernel.executesBody` in MonitorKernelBridge.lean proves a stronger sufficient condition. It is enough to construct one `AddressWire.Fragment` for `Free.interpreter` with the selector reserved, and a printer for its code. That means implementing the guarded front end, private access, response and endpoint logic, sparse scan, update and cleanup at the specified addresses. The two port operations in MonitorOracle.lean supply individual lookups. They do not implement the surrounding guarded instruction. No instance of this complete kernel is supplied.

### Individual oracle instructions

The private and shared access fragments have their own end-to-end printer proofs. `Free.Compact.OracleKernel.exact_prints` proves that the emitted bits are precisely the gate lists placed at the common-register addresses, including removal and restoration of the initialization mask. `OracleKernel.Limits.both` bounds the machine and decoder costs, every prefix of machine space, the seed, scratch and execution. `both_poly` permits varying profiles under the size and uniformity hypotheses in `Stable`.

Let k, a and r be the shared address, private address and row widths in bits. The mask contributes at most 2(3k + 5a) gates for the two traversals. The shared fragment adds 6r + 2k + 6e + 1. The private fragment adds 6f + 2a and the private evaluation cost given below. These are costs for the individual fragments. The proof of an entire selected instruction must also account for deciding which values to load and what to do with each response.

The old `MatrixOracle.Schedule` parser has no bitwise address transfer instructions. The bitwise path has its own parser. An original-format correspondence theorem for that path would require an additional translation or a different implementation. The lower bound in Wiring.md applies to the specified blank-header, full-domain placement.

## From printed bits to the source experiment

Under `ExecutesBody`, `Machine.seeded_output` identifies the output distribution of the parsed and seeded monitor on a registered packet with that of the source test for each coefficient vector, shared table and amplification mode. `Machine.sampled` proves equality of the mean win probability with full private-table sampling at each trial index covered by the coefficient budget. `Machine.seeded_no_private` and `seeded_at_any_tape` show that the compiled circuit has zero remaining private calls and is independent of the private tape.

For a mode with 2^ℓ draws, `Machine.physical_at` compares both Boolean branches of the binary experiment with `publicCPABranch`. Its private-call bound must hold for every packet. `physical_branch` uses the instruction printer clock and `padded_branch` uses the entire padded printer clock. These are different choices of seed length for the same output law.

## Compact resource bounds

Use m ≥ 1 bounding u, the challenge cap, source work width, q, and every profile parameter in `PublicGen.Expr.Covers`. Let L be the actual number of instructions in the middle circuit. It is measured once per packet. The following are upper bounds in MonitorPrice.lean and MonitorBoardBudget.lean.

| Quantity | Upper bound |
| --- | --- |
| Work width before the final scratch bit, W | 70,356,342 m^10 |
| Selector pair with all port transfers, per tick | 7,313,716,384 m^10 |
| One pass through a printed phase, A | 4m (L + 7,313,716,384 m^10) |
| One detector, B | 479,437 m^6 |
| Number of instructions printed, G | m + A + 2m(2A + B) + B |
| Bits emitted, H, with W set to its upper bound | 2G(3 + 2(3W+3)(23+2m)) + 8m + W + 4 |

The printer emits each probe body once. Execution also visits inverse blocks. With c private calls in the middle circuit, MonitorQueries.lean gives the exact private-call count of the parsed pass as

    (1 + 8q) · 4q · c + (8q + 2)(2u + 1).

This count uses the new detector with 2u + 1 calls. The older full-domain placement in Wiring.md uses a different detector with 2u + 2 calls. If the middle circuit makes h shared calls, `Machine.shared_trial` gives exactly (2i + 1)(1 + 8q)4q h shared calls in the seeded trial at index i, excluding matrix registration. `joint_clock` bounds the sum of the private evaluation count and shared queries by replacing c in the pass formula by half the instruction printer clock, rounded down, and multiplying by 2i + 1.

Let a be the private address width and t the private-call capacity. The seed has 2ta bits. The private evaluation charge is bounded by 4t(6a³ + 2a² + 3a) + a. A shared address switch and query costs 6e + 1. The per-instruction ceiling adds these prices to 25P+4 and the flag rate on the entire register. `fee_le` bounds the execution fee at index i by ((2i+1)3H+2i) times that ceiling. For one detector with t ≤ m, the seed plus execution charge is at most 38,834,400 m^10, and the corresponding storage is at most 70,356,397 m^10 bits.

For a more precise execution bound, `Machine.invoice` separates the three components of a tick. If R is the bit width of saved history, Y is payload width and S is the one-way selector bound, the price before the trailing identity of a phase is bounded by

    4q · (charge(t, body) + 4(R + 3Y) + 2S(25P + 4)).

Here charge is a sum over the actual elementary instructions at capacity t. The transfer term counts CNOTs. The selector term only pays the local rate. A full pass pays one initialization, 1 + 8q phases, 8q + 2 detector executions, and the flag and phase gates. Amplification multiplies this pass bill by 2i + 1 and adds i phase operations and reflections on the full register.

### Execution after parsing

`AddressWire.split_pass` charges Horner evaluation only at the private calls. If m also bounds L and the maximum trial index r, `Machine.execution` proves the following bounds at every i ≤ r. Here t uses the actual private-call count for this packet.

    t = (2r + 1)((1 + 8q)4q c + (8q + 2)(2u + 1)) ≤ 198 m⁴
    seed bits = 2ta ≤ 396 m⁵
    seed generation and execution ≤ 52,000,000,000,000 m¹⁴
    execution storage ≤ 141,000,000 m¹⁰ bits

These estimates include the seed, reversible evaluation scratch, reverse passes and reflections. They exclude packet preparation, printing, parsing and sampling the trial index. A packet-dependent count alone cannot determine a seed length that must be fixed before the packet arrives.

### Complete machine costs

`Machine.full_certificate` in MonitorFullCosts.lean connects `MatrixOracle.Monitor.Corresponds`, both branch probabilities, recovery from the actual padded output, the seed capacity and the cost of every printer prefix. For padded clock g, the per-pass budget is 3g. At r = 2^ℓ − 1 the capacity is (2r + 1)3g, independent of the packet.

The size parameter M covers the dimensions, index, packet and draw lengths, probes, r, work width and the three generator clocks and state counts in `AddressWire.Budget.Covers`. `Machine.Counters` adds the times and state counts of the user, cap and source-clock machines.

| Cost scope | Time | Space |
| --- | --- | --- |
| Public packet, cache, public draws, field setup, matrix rows, width and clock generation, padded printer, parser, seed, scratch and amplified gates | 6,400 M⁷ | 900 M⁵ |
| All preceding costs plus the three public counters, window search and ℓ random index bits | **6,516 M⁷** | **1,004 M⁵** |

`Machine.full_poly` proves that the complete budgets are polynomial in the family index whenever the number of draws is polynomial. `full_modes` specializes this to the ordinary and standard amplified windows. These uniformity statements use a supplied uniform engine. M includes the actual clocks and state counts. Bounding the number of emitted gates by itself does not bound the time to print them.

## Rechecking

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root with the pinned dependencies. The resource manifest, axiom audit and release statement checks include the common-register modules.
