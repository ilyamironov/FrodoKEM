# A compact monitor with a private oracle port

The compiler in `FreeMonitor.lean` builds one script from the public source, the size index, the public packet and the registered matrices. [Free.corresponds](FreeMonitor.lean) proves `MatrixOracle.Monitor.Corresponds` for this builder and the full adaptive source language with positive user and challenge counts. [Free.short_eq](FreeResult.lean) identifies its game with the source game using a finite seed. Neither theorem assumes a circuit implementing the interpreter.

The original [MatrixOracle.Corresponds](MatSchedule.lean) also requires a `MatrixOracle.Schedule` that generates a tape of physical tokens from the serialized packet. Its parser must give the same source semantics. The target of the current proof is still an assembly program whose local nodes may contain arbitrary fixed unitaries. The uniform finite-alphabet compiler and its elementary-gate time bound remain open for this layout.

## Why private-tape independence holds

1. [TapeWitness](TapeWitness.lean) proves that every tape admits a coefficient representation agreeing on all encoded addresses, with zero answers off the encoding. Interpolation may be exponential. It appears only in the proof. The executable script has no coefficient argument.
2. [FreeFinish](FreeFinish.lean) computes the private digest, the candidate key and the final address, including the fallback branch. [FreeCascade](FreeCascade.lean) proves that reversing the dependent queries clears the ports. [FreeFinishRun](FreeFinishRun.lean) proves locality on the address fibers. This allows arbitrary superpositions of instructions and addresses.
3. [FreeBody](FreeBody.lean) combines the endpoint, the held-slot reads and a shared scan. The scan temporarily stores one digest per user. [FreeFamily](FreeFamily.lean) implements the common query sequence while letting local operations depend on these digests. [FreeDetectInspect](FreeDetectInspect.lean) treats the probe and terminal tests.
4. [FreePadTick](FreePadTick.lean) relates a tick on the public capacity of `2*q` entries to a live column at the actual height. The compiler can allocate the same workspace before learning any branch outcomes. [FreePadBasis](FreePadBasis.lean) lifts the result to the whole script. [FreeScriptIndexed](FreeScriptIndexed.lean) uses parsed boot, pre, post, probe and terminal readers. [TapeWitnessRefines](TapeWitnessRefines.lean) transports their semantics back to the original source.
5. [FreePrimitiveRun](FreePrimitiveRun.lean) separately proves that a short uniform bit string suffices for exact mean success on each trial through the prescribed amplification bound. All calls within a trial use the same coefficients. The short seed need not encode each individual tape.

## Exact calls and bit costs

Let `u` be users, `c` the challenge cap, `w` source work bits, `q` the source generator clock, and `r` the maximum amplification index. Define `a = Figure5LimitedEncoding.bits p` for the private address width, `f = 8*p.secBytes` for the private reply width, and `n = p.n`, `d = p.d`. The parameters `u`, `c`, `w` and `q` are supplied by unary generators. Bounds are polynomial in the counts and the profile bit lengths.

[Free.exact_calls and Free.exact_queries](FreeResult.lean) count a full pass including the terminal decision.

| Operation | Private reads | Shared reads |
| --- | ---: | ---: |
| Held-slot access and endpoint per tick | 4 + 6 | 0 |
| Shared expansion and scan per tick | 4u | 16q + 10 |
| Probe or terminal test | 2u + 2 | 0 |
| Complete pass, with V = (1 + 8q)4q ticks | P = V(4u + 10) + (8q + 2)(2u + 2) | G = V(16q + 10) |

For q = 0 there are two terminal visits and no instruction ticks. A trial at index i uses 2i + 1 passes. The matrix cache is initialized once.

[Free.Primitive](FreePrimitive.lean) gives the following prices in the model of the repository.

| Quantity | Bound |
| --- | --- |
| Private read budget t | (2r + 1)P |
| Uniform random seed | 2ta bits |
| Private evaluation v per read | 4t(6a³ + 2a² + 3a) + a |
| Matrix cache | un²d bits and a 128 + n bit row port |
| Setup | un(2(128 + n) + 1) + 2ta + a³ + 1 |
| Extra private registers beyond the compact hardware | uf + 3(a + f) bits |

For shared-query price x and fixed-unitary price y, the complete mixed time bound is

```
B = (4u + 10)v + (16q + 10)x + (blocks + moves + 2u + 6)y
D = (2u + 2)v + (operations + 5 − (2u + 2))y
pass = (1 + 8q)(4q(B + 2y) + y) + (8q + 2)D + (4q + 5)y
total = setup + (2r + 1)pass + 2ry
```

The explicit functions are [blocks](SynthLocal.lean), [moves](WidePortHeldCost.lean) and [operations](WideReadMeter.lean). [Free.charged](FreeCosted.lean) proves this bound on the compiled program, removing the nominal local price for each private read before charging v. The implementation of the address routing and the local choices is outside the private evaluation price.

[Free.live](FreeCosted.lean) bounds the execution workspace by

```
128 + n + un²d + 2ta + indexedJointBits + a³ + 1 + Horner.scratch p (2t).
```

[The indexed width](FreeWidthIndexed.lean) includes the phase counter, a single reusable selector register and [the complete board](FreeWidth.lean). [Primitive.polynomial](FreePrimitive.lean) allows the profile dimensions, bit lengths, user and challenge counts, source width, clock, amplification bound and tariffs to grow polynomially. These are execution bounds. Generating and parsing the whole program would require an additional account.

[Free.components](FreeParts.lean) also bounds the supplied reader directories, parser work, selected replies, writes and scan traces at the padded depth and the actual private seed length. The bound permits different operands on every forward and reverse visit. It overlaps the private-query account and assumes that the selected operands have been prepared.

## Public generation and remaining work

[Free.Printed.preservation](FreePreservation.lean) combines the source cost and monitor theorems with two public binary printers. [FreePrinted](FreePrinted.lean) installs the direct address printer in every probe and terminal test and proves equality of the resulting scripts. [PublicGen](PublicGen.lean) proves exact binary parsing for that address block and polynomial cost at fixed profile. [PublicGenCost](PublicGenCost.lean) proves a varying-profile bound for the digest loader including generation, parsing, execution and scratch. These component bounds overlap the monitor account.

[PublicGenSelector](PublicGenSelector.lean) proves that the forward and inverse selector rows agree with a numerical sequence of gate fields. [Selector.seedReader](PublicGenStart.lean) generates the initial layer from public counts, the source length and the pass and tick counters. It calculates the [cursor values](PublicGenCursor.lean), [history connections](PublicGenTag.lean), [challenge counters](PublicGenSeed.lean) and [clock](PublicGenClock.lean). Each tag connection is a gate on a history wire. The printer never needs the value on that wire. [PublicGenExtract](PublicGenExtract.lean) prints the final extraction layer.

[The compact reader compiler](Opcode.md) now supplies the entire opcode reader and installs all five direct readers. Its public generator has an exponential static state count in the literal ciphertext width. The common register embedding and its width generator are verified. The final physical compiler theorem remains conditional on leaf implementations and their uniform printer. See the linked note for exact hypotheses and proved cost bounds.

## Checking the development

The resource module manifest and axiom audit include this development. From the repository root, run `sh Lean/MultiTarget/check.sh --resources` with the pinned Lean dependencies. The separate release-statement checker covers explicit equations and bounds. Kernel replay and axiom inspection also cover existential layout statements and polynomiality.
