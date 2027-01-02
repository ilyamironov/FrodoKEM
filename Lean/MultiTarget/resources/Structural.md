# Structural compilation of the adaptive monitor

The [full adaptive compiler](Pulse.md) produces polynomial-length gate tapes for every measured source family. Lean proves correspondence and polynomial execution time and space, including primitive costs. The [indexed readers](ReaderFive.lean) let one machine generate the tapes for every size with polynomial time and space at fixed profile. The earlier exhaustive construction and its lower bound are described below.

## Scope of the results

The profile is fixed. The theorems use the existing order on derivation addresses, nonzero user and challenge counts, and the [public matrix interface](MatrixAccess.md). Short theorem names in this section are in `UniformGate.Routed` except for `UniformGate.Direct`.

| Input | Verified conclusion | Main theorem |
| --- | --- | --- |
| Any `Source.Family` | The adaptive monitor has polynomial wire count, tape length, execution time and execution space. | [Joint.Switch.full_execution](PulseFull.lean) |
| Any such family with a separate printer for each size | Full charged time is polynomial. Finite control alone costs at least $2^n$ space. | [Joint.Switch.full_specialized](PulseResources.lean) |
| Any such family with its uniform size generators | One polynomial schedule for all sizes, including generation and primitive costs. | [Joint.Switch.Focus.preservation](ReaderFive.lean), [primitive costs](ReaderPrices.lean) |
| Any `Source.Family` | One public function of the packet gives all instruction blocks. They satisfy `Checked` simultaneously for all oracle completions. The parsed scripts satisfy `Refines` and `Monitor.Corresponds`. | [Joint.checked](RouteChecked.lean), [Joint.refines and Joint.monitor](RouteRefines.lean) |
| Any such family and a chosen index $n$ | A finite machine prints the correct tokens for every packet at $n$. The original `MatrixOracle.Corresponds` holds at $n$, as does equality of the two readout modes on the machine output. | [Joint.corresponds and Joint.both](RoutePoint.lean) |
| Fixed user count, challenge count, work width and adaptive instruction list | A single machine works for all unary indices. Time and space are polynomial for both readout modes, including primitive costs. | [Joint.Fixed.preservation](RouteFixed.lean) |
| Work width $n$ and an empty program, or $n$ copies of a single X, H, T, inverse T or expansion instruction | A direct printer works for the entire family. User and challenge counts may vary according to `Sizes`. | [Example.Series.preservation](RouteExample.lean) with `idle` or `active` |
| Work width $n$ and $n$ repetitions of a fixed word with a measurement and conditional H | One machine prints the exact adaptive circuit. Ordinary and amplified time and space are polynomial, including primitive costs. | [Direct.Series.preservation](DirectUniform.lean) |
| Varying adaptive families with a uniform width generator and a uniform generator of these exact tokens | Both generators suffice for the original family theorem. The polynomial clock is constructed automatically. | [Joint.preservation](RouteFixed.lean), [clock construction](RoutePrintClock.lean) |

The distinction is between $\forall n\,\exists S_n$ and $\exists S\,\forall n$. The [pointwise printer](RoutePrintPoint.lean) specializes its finite buffer and transition table to $n$ and emits an empty list off that index. No upper bound on the growth of these tables follows from finiteness. The fixed-program theorem permits very large constants.

## A uniform family with growing measurement history

For any fixed word $s$ of X, H, T, inverse T and shared expansion instructions, [the source machine](DirectPrinterSource.lean) prints $n$ copies of $s$ followed in each copy by `observe, had`. All local gates in this family act on work wire zero. An outcome of one executes the Hadamard. Zero skips it. Each iteration leaves a new record, so the branch tree can have $2^n$ paths. The physical circuit stores one bit per observation and never lists the paths.

[Direct.Series.preservation](DirectUniform.lean) proves `MatrixOracle.Corresponds` at every size for **one** schedule and polynomial time and space for ordinary and amplified readout. User and challenge counts can vary according to `Sizes`. The [machine](DirectPrinterDemo.lean) prints a distinct record address at each iteration. [The stream identity](DirectCompile.lean) equates its tokens and width to the compiler result. [Direct.Series.both](DirectUniform.lean) proves the equality of the two implementations for each input and either readout mode. The proof also covers $n=0$ and the empty word $s$. [Regression checks](DirectRegression.lean) cover the zero-size machine, target selection, an incomplete observation and an unsupported pair.

Let $g=n(|s|+6)+5$ be the [source clock](DirectPrinterSource.lean) and $e$ the number of expansion instructions in $s$. The following charges refer to one compiled program before outer amplification.

| Quantity | Exact count |
| --- | --- |
| Shared expansion calls | $ne$ |
| Private calls and matrix setup calls | $0$ |
| Local leaves including padding and cleanup | $n(|s|-e+16)+20g+7$ |
| Elementary operations in one physical pass | $n(|s|+16)+28g+12$ |

[Primitive charges](DirectPrinterCost.lean) allow separate prices for private, shared and local operations. [Physical time](DirectPrinterPhysical.lean) also accounts for startup, the rate computation, repeated passes and reflections. [Serialized length](DirectPrinterLength.lean) charges unary addresses, so linear gate count does not imply linear print time.

### What the compiler accepts

[Direct.compile](DirectCompile.lean) returns a width and a list of tokens. [The decoder](DirectFlow.lean) accepts the straight-line operations of `Translate.next` interleaved with `observe` immediately followed by X or H. Targets can change between pairs. For example, `target, observe, x` advances the target, records the bit there, then flips that bit if the record is one. Unsupported cases return `none`. The proof of [compiled_refines](DirectCompile.lean) uses a common output width for every public packet at a size. [The resource proof](DirectPrice.lean) bounds width and token count for any accepted family, independently of the printer used. The uniform generation proof above applies to the stated repeating family.

[The path proof](DirectPath.lean) relates coherent recording to the measured source. The [reference proof](DirectSource.lean) handles both outcomes and inactive arms. [The gate proof](DirectRun.lean) writes the observed bit with a CNOT, then applies a controlled X or an exact controlled H. [The layout](DirectMap.lean) has a disjoint region for the other logical labels, using their event bit to satisfy the final test on unreachable columns. This part of the encoding appears only in the proof. [Equality of norms](DirectCarrier.lean) shows that the prepared state carries zero amplitude there. All padded probe tests are inactive in this fragment.

### Readout for the full instruction set

[The readout proof](DirectEventRead.lean) treats all adaptive opcodes. It evaluates the final event and every candidate test from the history and staged input bits. [The reversible circuit](DirectEventHardware.lean) computes one XOR output and clears its scratch space. [The column proof](DirectBasis.lean) retains the original register, including the sparse database, when adding the inputs for the test. [Polynomial resource bounds](DirectEventCertified.lean) cover the readout gate list, wires and serialized length.

The [staged bits](DirectEventBits.lean) include the visible work wires, the address tag, a blank-response flag, slot comparisons and one-hot entries for the [challenge and submission ports](DirectEventPort.lean). The polynomial counts use a fixed profile. They can have very large constants because the domains of ciphertexts and derivation addresses are then constant. Retaining the original register [adds its width to the detector space](DirectRetain.lean) and leaves the local gate bound unchanged.

The [staged implementation](StageApply.lean) supplies those inputs coherently. The [full monitor](PulseFull.lean) connects the tests to the active probe operations and their inverses on one layout, including `transform`, `challenge`, `decap`, `submit` and data-dependent cursor updates. [Uniform generation](Pulse.md#uniform-generation) describes how the five indexed readers locate each gate and its operands.

## What one pass does

Let $t$ be the running time of the source description machine. The physical timeline reserves $q=2t$ probes. Each branch has at most $d=4t$ controller nodes, counting both measurements in a decapsulation. The bound follows from the [generated instruction list](StructClock.lean) and the [transport rules](StructDepth.lean). In particular, an allowed submission can select an entry, probe, record the reply and clear the reply register. A forbidden submission resumes with a refusal. The challenge instruction updates the issue history or aborts on overflow.

The [instruction selector](StructStage.lean) indexes operations by pass and clock tick. The boot pass covers work before the first probe. The pre-pass for index $i$ executes its preparation. The post-pass executes its reference action and all local work up to the next probe. A branch that finishes early idles for the rest of the timeline. A split records the outcome once and directs later instructions using that record. The two directions of the swap matter on input columns whose records are already populated.

[Pass equality](StructRoute.lean) includes arbitrary unitary inputs and dirty records. [Readout equality](StructReadout.lean) checks the marked set and final event by following a single path. Only the known input column of the preparation is used. [The score theorem](StructScore.lean) then gives the same probability for a single readout or amplification. [The single-column checker](StructDirect.lean) uses one recorded arm at a fork and visits at most $j+1$ nodes to select tick $j$. This is a bound on navigating the reference tree. The typed selector still contains source unitaries and functions of a history. It specifies the action that a finite circuit must have on each column.

## From instructions to finite gates

[The assembler](StructTape.lean) takes lists of `Op` and emits tokens accepted by the original parser. A tape has one initial block, $d(1+2q)$ clock blocks, $q$ probe tests and one final test. If each block has at most $r$ gates, the listing size including probe delimiters is bounded by

$$
  (d+2)r + q((2d+1)r+1).
$$

For $w+1$ work wires the emitted token count is at most $3w+6$ times the quantity $1+\text{size}$. [The execution bounds](StructPrice.lean) charge the private hash evaluation, seed bank, flags, local gate costs, reflection scratch and amplification. The shared tagged XOR counts as one external call. The [family theorem](StructFamily.lean) additionally accounts for the uniform printer, setup, public matrix reads and parser. The profile is fixed. Some controlled port permutations enumerate the finite header space, so their constants can grow exponentially in the header width.

[The liveness proof](StructLive.lean) gives a separate occupancy bound on each history. The post-pass can increase the number of occupied seed cells by one, even when different histories encounter the query at different ticks. The sparse lookup uses a second spare slot for inverse routing. [The column theorem](StructElementary.lean) derives the support invariant, and [the composition proof](StructParts.lean) covers entangled inputs and all probe boundaries.

| Component | Verified action | Location |
| --- | --- | --- |
| Local instructions | Coherent dispatch including cursor selection, skip and conditional load. The exact controlled Hadamard uses the finite gate set. | [Columns](StructControlAtom.lean), [cost](StructControlCost.lean) |
| Observation | Compute and clear the measurement controls. Swap the blank record with either outcome, including on invalid raw codes. The packed version uses a new outer record and a clean suffix. | [Observation](StructObserveSemantics.lean), [record](StructObserveAtomSparse.lean) |
| Controlled oracle calls | In-place enable with two calls to the corresponding XOR port, preserving the other header fields. | [Parsed calls](StructPortTape.lean) |
| Boolean formulas | A formula of size $s$ uses at most $78(2s+1)$ X, CNOT and Toffoli gates, with $3s+2$ clean reusable bits. | [Compiler](StructExpr.lean) |
| Sparse query | Route a staged address, decompress the selected cell, write the seed and prekey, recompress and reverse the route. | [Complete packed-state equality](StructQuery.lean), [gate and wire bounds](StructPortRoutePrice.lean) |

The [sparse query](StructPortRouteLive.lean) for a database of capacity $Q$, $a$ address bits, $b$ seed bits and $f$ private reply bits emits at most

$$
156\,\mathrm{routeBudget}(Q+2,a,b) + 69b + 4f+6
$$

operations. The [controlled private query](BitPort.lean) uses two calls and $4f$ Toffolis since $f$ is a whole number of octets. The private hash evaluator has its own primitive cost. The [norm argument](StructPack.lean) upgrades coordinate equality to full vector equality, including every scratch wire. The [parsed query](StructQuery.lean) assumes that the address bits and matching private-port tag are already in position.

## The earlier exhaustive construction

1. [Exact local synthesis](RouteExactCore.lean) exhibits an injective encoding and a list of local gates that realizes a unitary on that encoding. [Changes of encoding](RouteRename.lean) use comparisons and swaps. [Composition](RouteCommon.lean) and [controlled branches](RouteExact.lean) combine these lists without introducing arbitrary rotations.
2. [The measured query](RouteRead.lean) preserves the original address tag and spectator bits. The seed and prekey occupy the specified parts of the reply. Its [parsed action and resource bounds](RouteReadPrice.lean) apply on the sparse support, including entangled inputs. The exhaustive compiler uses a separate full-capacity instance for equality on arbitrary columns.
3. [Generation](RouteReadGenerated.lean) and [tick synthesis](RouteReadTick.lean) cover every adaptive opcode and recorded branch. [The public program](RouteGenerated.lean) uses the registered matrix rows for re-encryption. The [registration proof](RouteChecked.lean) connects this computation to the encryption used by the original test.
4. [Initialization](RouteInitialize.lean) fetches the private and shared bits through the existing ports. A [single choice of width](RouteBatch.lean) covers all packets, passes and ticks at a size. [Joint.slot](RouteStep.lean) implements a tick for every value in the fetched bank with the same local gate list. [Joint.read](RouteEvents.lean) checks the marked and final events on that layout. The packet includes no private oracle completion.
5. [The game equalities](RouteGame.lean) refer to the parsed program. `Joint.advantage` identifies the CPA term, and `Joint.cca` carries over the existing public failure premise and loss. [Joint.actual](RouteCharged.lean) identifies the code run by the finite machine with that program.

The exhaustive construction is noncomputable Lean code. In particular, `Joint.build` uses choice to select a common width and gate lists from proofs of existence. The selected lists depend on public data. Their correctness proof quantifies over every private tape and shared table. This establishes a finite implementation at each size without providing a tractable algorithm for constructing the lists.

## What is charged

[Joint.actual_queries](RouteCharged.lean) gives the exact matrix setup charge and port counts for the program from the machine, before outer amplification. For $u$ users and profile $p$, the costs are

| Resource | Charge |
| --- | --- |
| Public matrix setup | $u\,p.n\,\mathrm{rowPrice}(p)$ gates |
| Private calls | $2\,\lvert\mathrm{Figure5QuantumCPA.Addr}(p)\rvert$ |
| Shared expansion calls | $2\,\lvert\mathrm{Shared.Address}(p)\rvert$ |

For each address the [fetch circuit](MatFetchAll.lean) queries its port, copies every bit, then queries the port again to clear the reply. The [cost comparison](Pulse.md#concrete-costs) separates local work from calls. [Joint.oracleCost](RouteCost.lean) counts the two ports with independent prices and zero price for local gates. [Joint.charged](RouteCharged.lean) uses the full [schedule accounting](MatScheduleCost.lean) for all iteration draws, including setup, printing, parsing, scratch space, reversible private evaluation, local gates and the amplification window. A bound on the number of oracle calls alone gives no bound on the local work.

## Why the exhaustive tape is too long

Take one user, one challenge, $n$ spectator work bits and an empty source list. The source instruction printer halts in one tick. Fix a blank database and an accepting output bit. Varying only the spectator bits gives $2^n$ different accepting labels. The [detector](RouteLowerScan.lean) processes them individually even though all the labels give the same answer.

* [Joint.stream_min](RouteLower.lean) proves a lower bound of $2^w$ tokens for every packet selecting empty code at work width $w$. `Lower.no_printer` rules out a uniform polynomial printer of the resulting stream on the example family.
* [Lower.cost_floor and Lower.not_efficient](RouteLimits.lean) carry the obstruction through the actual output buffer at halt and both charged resource functions of the size-specific schedules, even with no amplification.
* [Example.empty_length](RouteLinear.lean) proves that the direct compiler emits exactly $6n+23+5\,\mathrm{Physical.wires}(p,0,1)+3\,\mathrm{Source.Translate.spill}(p)$ tokens on that same source. It directly tests the output and response bits.

The example isolates a cost of enumerating labels. The [new construction](Pulse.md#construction) computes the active operation and event bits directly. It has a polynomial tape even for the full language. The [lower bound for its specialized printer](PulseTimed.lean) concerns the size of that printer's control table.

## Verification

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root. The [statement rules](../../Tests/claims/resources.txt) check the terms used in the conclusions. The [axiom audit](../ResourcesAudit.lean) includes the compiler, machine, resource and lower-bound theorems.
