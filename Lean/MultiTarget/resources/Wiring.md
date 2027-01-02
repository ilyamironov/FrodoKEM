# Compact compiler with bitwise oracle addresses

**Follow-up.** [Common-register assembly](BodyPrinters.md) now reduces the five body printers and phase proofs to one reusable instruction circuit.

**Status of this stage.** The public adaptive reader is verified. Lean also verifies a physical detector for every probe and terminal decision, and a conditional compiler for a new binary gate format. The full compact physical theorem remains open.

The names below abbreviate `Frodo.Security.SeedOnly.UniformGate`. The input is the original adaptive `Source.Family`, with uniform size generators and positive user and challenge counts. The zero-tick case is included. All existing source and target definitions are unchanged.

## The two exponential costs

### 1. Dispatch on literal operands

A source machine with S states has at most 9S transitions since each of its two heads sees one of three symbols. The original printer allocated a branch for every possible opcode, including every ciphertext. `Simulation.UniformCircuit.Machine.card_letter` in SlimAlphabet.lean bounds the number of distinct outputs of the transition table by 9S. The subtype is enumerated from emitting transitions. It never scans the ambient opcode alphabet to find those outputs.

`PublicGen.Slim` uses this smaller machine to replay the source, with a separate end marker. Both selector directions, the controller, probes and final test consume the new replay. `packets_eq` proves bit-for-bit equality with the old five-reader stream on every packet. The proof covers source machines that emit nothing. The rank reader also shares the continuation for the two marked symbols.

In SlimPrice.lean let b denote public-key bits, n the unary input index, k the user-count generator clock, u the user count, q the source clock, R the stack reserve and j the index counter time. The cost of one fetch is bounded by

    M = n + R + 2k + 2bk + b + 7 + bu + 2q + 2(j + 9S) + 1
    fetch time ≤ 2,000,000 M³

`fetch_states`, `Read.slimStates_poly` and `row_states` bound the control cost of the fetch and dispatch. If each arm takes at most B states, the selection adds at most (9S + 1)B states to the test. This bound still pays for the source description and the arm implementations. The entire printer has a fixed-profile polynomial clock. There is no claim of a profile-independent bound for all the arms.

`Free.Slim.corresponds` and `Free.Slim.preservation` in SlimMonitor.lean prove `MatrixOracle.Monitor.Corresponds` and uniform polynomial resource bounds for the complete adaptive evaluator. Its account charges one public printer, splitting, directory scans, parsing, setup, amplification and private Horner arithmetic. The shared and fixed-unitary tariffs remain parameters. `bit_limits` gives the explicit reader size and parsing bounds under `PublicGen.Expr.Covers`.

### 2. Literal swaps of oracle addresses

With a fixed blank header, one literal address swap can bring at most one new address pair into the reachable set. Operations on the reply and work bits cannot enlarge that set. A correct full-domain lookup has to distinguish two tables that differ only at any chosen address. The amplitude argument in AddressLimit*.lean applies to arbitrary quantum superpositions.

Consequently a private lookup satisfying the original `Free.Lower.Ready` certificate needs at least `privateCount p − 1` swaps. The shared bound is 2^(8 seedSEBytes + 1) − 1. In the compact placement let

    b = (8n + 64)d + 8(saltBytes + secBytes)

where n and d are the matrix dimension and coefficient width. `Free.Compact.terminal_calls` proves that the final test requires exactly 2u + 2 private lookups, even when q = 0. AddressTime.lean, AddressStates.lean and AddressScheduleFloor.lean prove

| Quantity for the original placement | Lower bound |
| --- | --- |
| Gate count of the final block | (2u + 2) × 2^b |
| Printed tokens and printer clock | 2(2u + 2) × 2^b + 1 |
| Number S of printer states | 18S ≥ 2^b |
| Schedule time and space budgets | Each at least 2(2u + 2) × 2^b + 1 |

For standard FrodoKEM-640, b = 78,144 and S ≥ 2^78,139. The space statement concerns the repository's allocation budget. The lower bound applies to this placement and its per-lookup obligation over the entire encoded space. Other embeddings or a proof on reachable states may avoid it. Fixing a finite profile also allows an enormous constant in a polynomial in the family index.

## Bitwise address implementation

`AddressWire.Instr` retains the old gates and adds indexed CNOT transfers plus two queries on raw address wires. Replies use the original header. The shared query switches the selected seed into position, performs one query and reverses the switch. The private circuit evaluates the finite-seed polynomial on raw bits. Its logical interpretation uses a typed address. They agree on valid private addresses with the required idle port. Invalid raw inputs need a separate argument.

Let a = private address bits, f = 8 secBytes, s = 8 seedSEBytes, k = 1 + 2s and y = shared reply bits. Let D bound total private calls over all passes. Define

    Q(D,a) = 4D(6a³ + 2a² + 3a) + a

The seed takes 2Da bits. `AddressWire.Bridge` moves the reply with two networks of three CNOTs per bit, loads the address, invokes the oracle and restores the work wires. The following bounds exclude the block terminator.

| Operation | Instructions | Gate charge |
| --- | --- | --- |
| Shared | 6y + 2k + 1 | 6y + 2k + 6s + 1 |
| Private | 6f + 2a + 1 | At most 6f + 2a + Q(D,a) |

`AddressWire.Print.lookupT` and `lookupH` are uniform binary printers given wire counters. The exact time and state bounds are in AddressPrintBridgeCost.lean. `Free.Compact.scanFragment` and `directFragment` instantiate the shared scan and the direct private port on the compact layout. Masking and unmasking add at most 2(w + 1) gates for w = `placeWidth`.

### The complete detector

`WideRead.Board.wired` implements preparation, the data-dependent query and the final check on the detector board. It uses one raw private invocation for the middle operation. `WideRead.address_coded` proves the prepared address is canonical for arbitrary source pins when temporary wires start clean. `wired_clean` covers all superpositions supported on the initial board. `wired_column` connects the parsed circuit to the adaptive source predicate for every interruptible probe and final test. On every output of nonzero amplitude both address buses are empty.

This implementation uses 2u + 1 private calls, including preparation. It replaces a pair of load and uncompute queries in the old detector. `wired_length`, `wired_bits` and `wired_bill` give an overhead of 6f + 2a above the existing board operation and gate allowances. This result concerns the isolated detector. The original whole-monitor query count is unchanged.

## Uniform assembly and bounds

`AddressWire.Fragment` requires gate syntax and two simulation proofs per source occurrence, for logical and coefficient-based execution. Composition and reversal preserve both. `AddressWire.Synthesis` collects these witnesses for the forward blocks of an assembly script. The compiler derives the reverse sweeps, common signal and initial state. `Free.Wired.Bodies.printers` derives the two counters and combines the five body scripts into a single public machine.

For G instructions, t probes, signal index j, header width H and work width w + 1, the bit length L satisfies

    4G + 4t + j + 4 ≤ L ≤ 2G[3 + 2(3w + 3)(23 + 2H)] + 4t + w + 4

The parser agrees with the uninstrumented reader on all bit strings. For a padded public clock g ≥ L and slot size B = 23 + 2H + 3(w + 1) + 5 + g + 1, `Binary.Paid.fields_run` gives time at most 16(g + 1)B and space at most 5(g + 1)B in the fixed-slot model.

For amplification index at most r, set D = (2r + 1)3g and P = H + k + a + w + 1. The execution portion of `AddressWire.Budget.paid` uses

    K = 25H + 4 + (6s + 1) + Q(D,a) + (2t + 6P + 9)
    execution time ≤ 2Da + (D + 2r)K
    execution space ≤ P + (H + 1) + Q(D,a) + 2Da + 2t + 2 + P

The complete account includes the width, clock and listing printers, packet, draws, matrix cache, field setup, parser, seed and execution. Matrix preparation charges u n (2(128 + n) + 1) gates. `AddressWire.Budget.Covers` requires M to bound 1, the input index, packet and draw lengths, user and challenge counts, matrix dimension and address bits, H, w, t, r and all three printer clocks and state counts. Then `Free.Wired.bit_bounds` gives time ≤ 6400 M⁷ and space ≤ 900 M⁵. The execution part alone is ≤ 5166 M⁷ and ≤ 429 M⁵ under the smaller hypotheses of `kernel_bounds`. These exponents include machine costs as inputs. They do not bound every printer clock in terms of source bit lengths alone.

## Remaining proof obligation

`Free.Wired.verified` in AddressVerified.lean proves uniform polynomial time and space for the ordinary and amplified cases, together with `MatrixOracle.Monitor.Corresponds`, **given** a `Plan` and `Bodies`. `Free.Wired.seeded_output` proves equality with the adaptive evaluator for every coefficient vector, shared table and amplification mode under these inputs.

A complete proof must construct those inputs from each source family. That entails placing and printing the detector together with the coherent selector, guarded operations, preparation and cleanup on the same register. In particular, the clean-board proof is weaker than a simulation of every dirty intermediate state. A composite proof must carry the clean-state invariant through composition and reversal. The unchanged `MatrixOracle.Corresponds` additionally requires a `MatrixOracle.Schedule` over the original token alphabet. The new binary instructions have a separate parser and no translation back with a scalable bound has been proved.

## Rechecking

Run `sh Lean/MultiTarget/check.sh --resources` with the pinned project dependencies. The modules are registered in modules.txt. ResourcesAudit.lean inspects the public theorems and Tests/claims/resources.txt checks selected equations and bounds.
