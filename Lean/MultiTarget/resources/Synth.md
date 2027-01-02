# Compact adaptive monitor with indexed readers

The main result is `Coherent.Synth.Read.compact` in [SynthCompact.lean](SynthCompact.lean). Names are relative to `Frodo.Security.SeedOnly.UniformGate`. For an arbitrary adaptive source family, positive user and challenge counts, a registered public cache and supplied private coefficients, Lean proves equality of the full output law with `publicTest` in every mode, including randomized amplification. **One circuit handles every shared expansion table.** The implementation uses the direct bit order and the scratch size below.

[Read.columns](SynthColumns.lean) establishes the repository's `Columns` predicate for that same instantiation. It covers boot, the pre- and post-probe basis columns, the marked support of each test and the final decision. It follows from [script_basis](SynthBasis.lean) and [Rel.basis](SynthTransportBasis.lean). The coefficient vector is an argument to the script builder. This limits the quantifier over private tapes.

## What runs

1. Startup initializes the port. For every tick in boot, pre-probe and post-probe, the indexed reader fetches a program and its adjoint. They compute and erase the selected instruction and its operands. [SynthIndexed.lean](SynthIndexed.lean) executes the body between those programs. The reversible port permutation in [SynthPorts.lean](SynthPorts.lean) works with a dirty destination. The reader register is clean again on exit.
2. Predicate-controlled expansion uses a single borrowed row and two shared lookups. The other operations include a held-slot read, ordinary gates, observation, masked digest and final hash, response, save, restore and deferred selection. See [SynthFront.lean](SynthFront.lean) and [SynthHashPiece.lean](SynthHashPiece.lean).
3. The circuit scans sparse slots, conditionally stores the selected value and undoes the scan. [SynthWrite.lean](SynthWrite.lean) proves the write preserves the visible data used by the scan, so cleanup works on superpositions. Ticks that leave the record unchanged also pay for the scan.
4. Indexed detectors supply the probe tests and terminal test. [SynthReadScript.lean](SynthReadScript.lean) assembles the script. [SynthTransport.lean](SynthTransport.lean) propagates the clean-register invariant through inversion, flags and readout.

[SynthReader.Family.five](SynthReaderFamily.lean) covers boot, pre, probe, post and terminal. The selector and detector readers use a finite-control binary machine on serialized directories. [SynthReaderParse.lean](SynthReaderParse.lean) proves recovery of the intended programs at valid indices. Startup also has a direct printer from the serialized public packet, with parser and space bounds in `Startup.from_packet` and `Startup.packet_space`.

## Explicit bounds

Let q be the source clock, w the work width, u the user count, c the per-user challenge limit, t the parameter for 2t private coefficients, and r the amplification index. Write n and d for the matrix dimension and coefficient width, and s, f and z for the seed, field and salt lengths in bits. Let a be the sparse address width and b the private hash address width.

The source uses at most 2q history records. Their width is E = 1 + (1 + ((frameWidth + w + 1) + (1 + a)) + f). The chosen scratch size is k = 12E + 12. The general result [Read.verified](SynthReadResult.lean) also permits larger scratch and other aligned encodings.

| Quantity | Bound or equality | Module |
| --- | --- | --- |
| Padded slots | m = 4q + 2 | SynthWrite |
| Shared calls per tick | 4m + 2 = 16q + 10 | SynthQuery |
| Ticks after amplification | V = (2r + 1)(1 + 8q)4q | SynthAccounting |
| Shared calls after amplification | V(16q + 10) | SynthCalls, SynthCompact |
| Joint register bits | portWidth + Sweep.wires(p,w,u,c,q,2q) + allocation(p,w,u,c,q,k,t) | SynthSize, SynthReadResult |
| Printed bits for a row of at most L operations on B wires | (3B + 6)(L + 1)(23 + 2 · portWidth) | SynthReaderParse |

The 1 + 8q passes consist of boot and two visits to both pre and post at each of 2q probes. Each pass has 4q ticks. Each probe detector runs four times and the terminal detector twice. At q = 0 the tick count vanishes while startup and the terminal tests remain.

### Accounting for primitives

The structural tariff in [SynthBudget.lean](SynthBudget.lean) charges a fixed unitary as one local node. With price x per shared call and y per node, it bounds the circuit charge by
`V(16q + 10)x + ((2r + 1)nodes(p,w,q) + 2r)y`.

[SynthAccounting.lean](SynthAccounting.lean) gives a separate account of readers, shared queries, sparse arithmetic and selected record operations. It uses x per shared lookup and y per elementary operation or machine step. The upper bound in `Account.time` is

```text
(2r + 1) [startup + (1 + 8q)4q · pair + (8q + 2) · test] y
+ V [2x + 2 · probeTime + Records.limit · y].
```

The two accounts overlap. Adding them would count some operations twice.

- [Bill.amplified_tight](SynthReaderTight.lean) counts directory reads, parsing, the selector and its adjoint, startup and the private primitive inside the detectors. The two invocations of the terminal test are charged even for an empty source. [Bill.live_le](SynthReaderBounds.lean) bounds storage including directories, machine tapes, parser and private scratch.
- [scan_time_pair](SynthScanApplied.lean) allows different inputs to the forward and inverse scans. For one direction, `probeTime = 2mx + m(2s + testTime + a + 7)y`. Here `testTime = 2uf + 2 · routeTime + 8(f + z + 2) + 1` and `routeTime = [2(18f + 10) + 2(128 + 8nd + n²d)]u + 8 + 1021n²d²`. The decoded operands, one-hot user index, digest, key and cached matrix inputs must already be available.
- [Records.spent_le](SynthRecords.lean) covers the selected reply, restore, save and selection write. The response trace charges six private reads to compute and clear three values. Each read costs at most `2b + 2(2t)(6b³ + 2b² + 3b) + b`, including address movement. The bound applies to each choice of operands. It excludes the logic for coherently selecting the corresponding program.

[Read.polynomial](SynthReadPoly.lean) and `Account.polynomial` prove polynomial growth of the stated bounds when n, d, s, f, z, u, c, w, q, t, r and prices vary polynomially. The row width, address widths, register allocation and history bound are derived. This statement takes u, c and q as counts, not their logarithms.

## Remaining obligations

The subsequent [private-port proof](Free.md) closes the first item below, removes the need to compute the live history height and gives binary printers for two detector components. This section describes the earlier coefficient-indexed construction.

The original [MatrixOracle.Corresponds](MatSchedule.lean) requires a single parsed schedule generated from public input, valid for every private tape. Three steps remain.

1. Replace dependence on the supplied coefficient vector in the builder with private accesses through the permitted port. The current `Columns` theorem uses the tape obtained by evaluating those coefficients.
2. Generate the selector and detector directories, actual history height and body wiring from the serialized public packet within a uniform cost bound. Public independence of height does not give a running time for finding it.
3. Lower the remaining predicate-controlled choices, operand preparation, permutations and fixed unitaries to the target alphabet. The primitive account above covers specific subprograms. It cannot be used as an end-to-end elementary gate count.

## Reproduction

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root with the pinned dependencies. The manifest includes all synthesis modules. The axiom report includes the existential layout and polynomial statements. The release statement checker separately checks witness-free output equalities and cost inequalities.
