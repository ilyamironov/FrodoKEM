# Adaptive compilation and the cost of a private address

[Work-wire compiler and measured costs](Wide.md) gives the latest status. The complete adaptive binary compiler now runs on the new layout with its original bank. The compact readout covers every probe and the final test. The remaining work concerns compact adaptive steps and their binary generation.

The current instruction set and frame have a lower bound that applies to every detector meeting the existing column specification. A change of layout removes that bound for the first transform. The general adaptive construction is still open.

## A lower bound on the original layout

[PackedBarrierPrint](PackedBarrierPrint.lean) gives a uniform source that emits exactly one transform at index 1, with one user and one challenge. Take any standard profile, either matrix generator, any public packet with the salt replaced by all-one octets, any matrix table, any sparse address order and any scratch allocation. Write $f=8\,\mathrm{secBytes}$ and $P=\mathrm{portWidth}$. For a single code that meets the local checks for every private tape, the first test block satisfies

$$
 |\mathrm{ops}| \ge 2^{f-1},\qquad
 \mathrm{blockPhysical}(d,\mathrm{ops}) \ge (2^f-1)(6P+2)+1.
$$

The second inequality holds at every tariff $d$. The proof counts just the literal header operations and the base charge. The same argument gives a lower bound of $2^f-1$ on the token clock and $(2^f-1)(23+2P)$ on the number of binary printing transitions. The public packet is fixed while the private tape varies. The generator cannot inspect that tape.

1. [PackedSupport](PackedSupport.lean) lists the private addresses mentioned in header reads and swaps. Each operation mentions at most two. Renaming unmentioned addresses commutes with every gate when the oracle is invariant under that renaming, including during coherent execution. The signal wire is unchanged by the renaming.
2. [PackedSupportTest](PackedSupportTest.lean) fixes a slot and varies the digest in the source derivation address, keeping the message and salt fixed. A constant private tape returning $d_0$ makes the test accept precisely the digest $d_0$. Nonzero salts rule out a match on the inactive default label.
3. [PackedBarrier](PackedBarrier.lean) swaps any two omitted digests. The first two results contradict one another unless at most one digest is omitted. The proof uses only empty databases and blank histories. The arbitrary initial source addresses are allowed by the universal input quantifier of `LocalChecks.read`.

This establishes a numerical bound for the current representation and correctness contract. The profile type is finite. The argument does not establish an asymptotic separation over an unbounded security parameter, a bound on a reachable-input-only contract, or a bound on arbitrary implementations of the game. It does not concern the security of FrodoKEM.

## A different layout for the same test

[PackedShadowRun](PackedShadowRun.lean) places the old binary register, including the complete source port, on ordinary work wires. The physical header starts free. A digest loader reads each public key twice, writes a separate digest slice per user and restores the port. [PackedShadow](PackedShadow.lean) uses the stored digest as the variable prefix of a derivation address. The suffix and final address depend only on the public packet. The coherent comparisons use the bit coordinates of the original private address.

[PackedShadowColumn](PackedShadowColumn.lean) proves that the parsed block gives the required flag on every input column at a first transform. More generally, `transform` applies whenever the replay selects a transform. This includes zero salts and profiles with empty salts. [PackedShadowTags](PackedShadowTags.lean) and [PackedShadowTotal](PackedShadowTotal.lean) handle the two default labels produced by inactive lanes. The bit at the final-address length identifies the longest encoding. The disjunction of this bit and the public-key length bit identifies the two longer encodings. This distinction matters because the shorter marker can be a payload bit on a longer address. The inactive derivation lane also tests the digest bank against the encoding of zero. [PackedShadowExample](PackedShadowExample.lean) specializes the proof to the same source and packet as the lower bound. The changed placement has its own injectivity proof. [PackedShadowBoot](PackedShadowBoot.lean) proves that an initial layer of X gates prepares the packed source blank state from the physical blank state and that the placement is injective even on the enlarged support. For $W$ work bits this uses at most $W$ instructions, $W+1$ primitive charge, zero queries and $(3W+6)(W+1)(23+2P)$ serialized bits. The detector block begins with the source in that placement. Its output may retain the digest bank, as the detector contract allows.

Let $u,c$ be users and challenges per user, $A$ the padded private address width and $w$ the original work width including its last bit. Define $N=uc(8A+4f+18)+1$, $L(P)=25P+4$, and $H(d,A)=4d(6A^3+2A^2+3A)+A$. The bounds in [PackedShadowCost](PackedShadowCost.lean) include both directions of each query and the reverse circuit.

| Quantity | Bound |
| --- | --- |
| Private calls | Exactly $2u$ |
| Operations | $B=u(f+8)+6N+1$ |
| Physical gate charge | $u(f+2L(P)+4+2H(d,A))+6N+2$ |
| Work bits including flag | $W=P+w+uf+N+2$ |
| Total register bits | $P+W$ |
| Binary description bits | $(3W+6)(B+1)(23+2P)$ |

[PackedShadowPoly](PackedShadowPoly.lean) proves separate polynomial bounds for standalone evaluation time, space and binary description length under polynomial bounds on $u,c,w,d,f,A,P$. Write $S=2dA+A^3+1$ for seed bits and the multiplication tensor charge. Add $S$ to the physical gate bound for execution time. The space bound is $S+(P+W)+(P+1)+H(d,A)$, including the header scratch and an upper bound on Horner scratch. The initialization cost above is separate. The binary description bound covers the emitted instructions. It does not measure the work to generate them.

[PackedShadowStart](PackedShadowStart.lean) combines initialization with this comparison in one parsed block. The time bound increases by $W$, the space bound stays the same and $B$ becomes $W+B$ in the description bound. `start_varying` proves all three polynomial bounds for this combined block. `coins_exact` proves equality of mean success with finite coins and a random private table for the measured flag, on either a supplied column or a fresh start. This holds with amplification when the query budget is $(2r-1)2u$ for $r$ possible draw indices. The numerical table below prices a single detector pass. It excludes initialization, seed setup, tensor setup, amplification and printing.

[PackedShadowNumbers](PackedShadowNumbers.lean) checks the following standalone upper bounds for $u=c=1$, $d=2$, standard profiles and both matrix generators. A larger caller must use the appropriate enclosing tariff.

| Level | $f$ | $A$ | $P$ | Original layout minimum operations | New operations at most | New physical gate charge at most |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 640 | 128 | 78,273 | 407,619 | $2^{127}$ | 3,760,427 | 46,037,212,669,967,992 |
| 976 | 192 | 126,721 | 628,419 | $2^{191}$ | 6,087,531 | 195,352,129,526,146,104 |
| 1344 | 256 | 174,081 | 864,515 | $2^{255}$ | 8,362,411 | 506,437,881,158,368,504 |

## Full-language components

- [PackedEval](PackedEval.lean) computes the controller decision for every adaptive opcode. [PackedEvalInput](PackedEvalInput.lean) takes the actual padded record bank as input. [PackedEvalRun](PackedEvalRun.lean) proves pointwise agreement of the terminal test with `Structural.test` for all probe indices and the final event. The input word to this test still refers to the semantic private data.
- [PackedBennett](PackedBennett.lean) and [PackedBennettDevice](PackedBennettDevice.lean) adapt the De Morgan gate templates and single-output Bennett XOR construction from [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/48326125909bb4936cc542bfe2571c8a462d8cc0/CslibFrontier/Computability/Circuit/Quantum). The upstream revision uses Lean 4.38.0-rc2. The port uses this project's Lean 4.36, postorder wires and local amplitude semantics. It includes a bit equality gate. The device uses at most $6n+1$ gates and $n+1$ clean scratch bits for $n$ nodes. See [CSLib-LICENSE](CSLib-LICENSE).
- [PackedDetector](PackedDetector.lean) compares two supplied live labels with $uc$ challenge pairs and handles work-bit and blank-field checks. It uses $D=uc(8A+8)+4f+4(w+1)+5$ nodes, where here $w+1$ is the source work width. [PackedEvalJoin](PackedEvalJoin.lean) composes the gate lists. With $t$ source instructions, register width $R$, output width $E$ from [PackedEvalCost](PackedEvalCost.lean) and $J=uc(2\,\mathrm{latchWidth}+7)+15$, the upper bound is $156(9R+tR(2J+1))+390E+\mathrm{blockPhysical}(d,\mathrm{prep})+6D+1$. The premise on the preparation circuit requires it to supply the right bits and clean scratch.
- [RoutePacked](RoutePacked.lean) proves the full sparse measured read including entry and exit conversion. [RoutePackedCost](RoutePackedCost.lean) prices the original conversion explicitly. It retains a factor $2^{\mathrm{frameWidth}}$. [RoutePackedHold](RoutePackedHold.lean) instead preserves the original address for all tags when given the repartitioned reply, enable and key wires. [RoutePackedStep](RoutePackedStep.lean) proves the scalar equality on the enlarged support for command and observation lists followed by an optional sparse read. The hypothesis identifying each adaptive tick with such a list is still needed.
- [PackedPrintComplete](PackedPrintComplete.lean) provides binary machine constructors, including indexed operands, packet loads, calls and Bennett gates. [PackedPrintSparse](PackedPrintSparse.lean) assembles five reader layers with their loops, signal moves, width and clock. [PackedPrintUniform](PackedPrintUniform.lean) derives uniform polynomial bounds from a common coefficient list paying the input generators and layer meters. The semantic theorem also requires the local checks for the same blocks.

## Obligations at this stage of the construction

A full solution must keep the work-wire representation valid through all adaptive ticks after initialization, including observation, selection, response, private queries and inverse passes. It must implement the remaining detector inputs for other opcodes and the terminal test. The sparse correctness theorem must use the new layout consistently for both step and read. Finally, all five binary layers must generate those same blocks with measured costs. The older exhaustive implementation and its fixed-profile preservation theorem are unchanged.
