# Adaptive compilation with the source port on work wires

The full adaptive compiler has a checked binary implementation on the new register layout. It still initializes the old exhaustive bank. The separate compact implementation has a detector for all generated programs and measured direct oracle primitives. Its steps and printer do not yet give an end-to-end compact compiler.

## Full generated machine

[WideLayout](WideLayout.lean) puts the $P$ bits of the source header before the existing $n$ work wires. The physical port is free and the scratch suffix has $P+3$ bits. This adds exactly $2P+3$ work wires. [WideBoot](WideBoot.lean) proves the initialization starting at a physical blank. The proof accounts for nonzero bits in the encoding of the source blank. [WideGate](WideGate.lean) proves forward and adjoint agreement on arbitrary amplitudes for local lists. [WideTransport](WideTransport.lean) lifts every adaptive step and read and excludes output amplitude outside the encoded state. This last fact is needed for reading the final flag.

[WideFamily](WideFamily.lean) proves **Monitor.Corresponds**. [WideFive](WideFive.lean) constructs the actual five indexed readers for boot, pre, post, probe and terminal test. Their transformed operand lists are printed by [WideLines](WideLines.lean). The same wire calculation handles temporary wires above a variable source width. The theorem **Wide.preservation** proves **MatrixOracle.Corresponds** for that generated schedule and polynomial time and space with and without amplification. [WideBinary](WideBinary.lean) proves the binary version, equality of output with the source test for all public inputs and modes, and preservation for any polynomial number of draws.

### Cost of changing the layout

- A local instruction produces at most $17P+15$ instructions. Initialization adds at most $P$ flips and no oracle calls.
- [WideCostFactor](WideCostFactor.lean) proves **Wide.blocks_factor**. At the same private capacity and iteration count the physical charge of the complete translated tape is at most four times the original charge. This covers probes, reflections, inverse execution and primitives. Printing and parsing have separate charges. The bound does not compare two independently chosen seed capacities.
- Let $w'$ be the translated last wire index and $G$ the old listing's one-pass physical cost at the chosen capacity. [WideCostVarying](WideCostVarying.lean) bounds the serialized bit count by $(3w'+6)(P+4G)(23+2P)$. Its diagonal theorem makes the dependence on the old physical cost explicit.

[WideCounts](WideCounts.lean) proves the following counts for the generated schedule before amplification. Put $K=128+8nd$, $F=8\,\mathrm{secBytes}$, $S=8\,\mathrm{saltBytes}$, $B=(8n+64)d$ and $R=8\,\mathrm{seedSEBytes}$, with $n,d$ the matrix dimension and coefficient width.

$$
 D=2^K+2^{2F+S}+2^{B+S+F},\qquad
 Q_{\rm private}=2D,\qquad Q_{\rm expansion}=2\cdot 2^{R+1}.
$$

Registration pays $u n$ row tariffs separately. **Wide.printer_floor** proves $(b+1)2D\le 10T_{\rm output}+7(b+1)$ for binary stride $b=23+2P$. For standard Frodo-640 the three exponents in $D$ are 76,928, 512 and 78,144. The port width is 407,619, so the translation adds 815,241 work bits. Moving the source port preserves this cost. [Wide640](Wide640.lean) derives the strict lower bound $T_{\rm output}>2^{78161}$ for both generators, independently of the adaptive source, packet and index. [WideOutputFloor](WideOutputFloor.lean) strengthens this from the declared clock to the actual output. **Wide.Lower.bits640** proves the emitted description itself exceeds $2^{78161}$ bits. **Wide.Lower.halt640** proves that any halting run takes more than $2^{78161}$ transitions and has more than $2^{78161}$ bits of final configuration space. This space model includes the write-only output tape. The result gives no comparable lower bound on private scratch space alone.

### Time and space including the generator

[WideLimits](WideLimits.lean) states the pointwise result **Wide.bit_limits**. The scale $s$ is [BitContract.scale](BitContract.lean). It adds the unary index, source width, public input, matrix cache, user and challenge slots, draw bits, row count and tariff, address and field lengths, port width, probes and maximum draw window. [WideMeter](WideMeter.lean) defines $g$ as the sum of state counts and time bounds for the six actual machines generating users, challenge count, source bound, output, width and target clock. Put

$$
 M=(2s+2)(16s+12)+27g.
$$

The checked limits are the time and space fields of [Bill.upper](BitBudget.lean) at $(s,M)$. It uses $M$ for each of setup time and space, emission time and space, clock and width, and $s$ for each input length and window parameter. In particular, define

$$
\begin{aligned}
 b_*&=23+2s+3(M+1)+5+(M+1),\\
 Q&=(2s-1)(10M+7),\qquad C=2Qs,\\
 L&=25s+4+2s+6(s+M+1)+9,\\
 H&=4Q(6s^3+2s^2+3s)+s.
\end{aligned}
$$

Then time is bounded by $M+(M+3s+4Mb_*+s^3+1+s^2+s+C+L+(Q+2s)(L+H))$. Space is bounded by $M+(M+Mb_*+2s+s^3+1+s+s+C+L+H)$. The charge includes the project's parser tariff and the private Horner workspace. The parser tariff is a cost model for a decoder. There is no transition-by-transition decoder proof here.

**Wide.fixed_limits** also proves existence of a common coefficient list for all input indices of each fixed family. Those coefficients can depend on the profile and source generators. The printer lower bound constrains their numerical values even for a source with a single instruction. The finite profile type precludes drawing an asymptotic separation from this example.

## Compact components

[WidePortFull](WidePortFull.lean) lowers arbitrary operation lists, including all four port operations, on the binary layout. The shared query switches the seed selected by its tag and switches it back. The private gate evaluates the supplied coefficients. [WidePortCost](WidePortCost.lean) bounds a list of $m$ operations with private capacity $t$, address length $A$, and extra per-shared-lookup tariff $\tau$ by

$$
 m((17P+15)(25P+4)+1+H(t,A)+6R+1+\tau)+1,
 \qquad H(t,A)=4t(6A^3+2A^2+3A)+A.
$$

It also bounds storage by $P+(P+n)+(P+3)+(P+1)+2tA+H(t,A)$ for $n$ input work bits. This is a **Shared.Circuit** implementation. Its direct work-wire lookup is outside the original token alphabet.

[WidePrintBill](WidePrintBill.lean) proves a binary machine bound for initialization with a digest per user. [WidePrintDigest](WidePrintDigest.lean) proves its exact $2u$ private calls, at most $P+u(F+8)$ operations, and primitive charge at most

$$
 P+u(F+2(25P+4)+4+2H(t,A))+1.
$$

[WideReadAll](WideReadAll.lean) covers every probe and the terminal read starting at the encoded sparse label with clean workspace. It prepares the decision bits, transform predicate, address and reply, then reads the actual last wire. The proof handles any generated opcode list, including selection and response, and every label of the program's actual height. **Board.physical_column** specializes to the coefficient implementation. [WideReadLink](WideReadLink.lean) proves the same readout on the common register, with an additional $P+3$ bits reserved for the step implementation. [WideSuperpose](WideSuperpose.lean) proves that running the physical detector, zeroing the marked components and uncomputing gives exactly the encoded source filter on any supported superposition. The controller reuses the project's Lean 4.36 adaptation of the CSLib Frontier Bennett construction described in [Packed.md](Packed.md).

[WideReadMeter](WideReadMeter.lean) counts exactly $2u+1$ private calls per standalone read. In addition to the loader, the primitive bound contains the packed controller, $6(u c(8A+4F+18)+1)+2$ for the transform predicate, and $78A(4u+3)+H(t,A)+78(2D_{\rm test}+1)+2$ for address generation and testing. Here $D_{\rm test}$ is the explicit slot comparison budget in [WideReadCost](WideReadCost.lean). Private setup costs $2tA+A^3+1$ separately. [WideReadPoly](WideReadPoly.lean) proves polynomial growth when these bit lengths and counts vary.

### Address-preserving sparse step

[WidePortTurnRun](WidePortTurnRun.lean) proves that the reversible adapter preserves the full source address and stages the enable, key and reply wires for the sparse query. It requires **BitRecord.Select.Aligned**. The proof **BitRecord.Select.aligned** supplies this for the direct wire order in [BitRecordSelect](BitRecordSelect.lean). [WideTurn](WideTurn.lean) proves forward and adjoint matrix entries on the common layout up to occupied database size $4q+1$, including the extra entry used in the reverse pass. The detector suffix is untouched.

[WidePortTurnStep](WidePortTurnStep.lean) proves **Turn.priced**. Write $q$ for the source clock, $w$ for source work width, $m$ for the number of commands, $x$ for the optional query bit, $J=2F+S$, and $h=4q+2$. Define

$
\begin{aligned}
 e &= 3+(P+R)+(w+1)+J+F,\\
 a &= (17R+15)(1+25P+4)+34e+33,\\
 r &= 2((R+1)h(2J+4)+2h^2(J+R+2)(2J+10))+2h(J+R+2)+R+1,\\
 N &= ma+x(156r+69R+4F+6),\\
 f &= 3(2R+F)+6+3J .
\end{aligned}
$

The forward and inverse circuits have the same shared query count, at most $N$. With the same private capacity $t$ and tariff $\tau$ as above, the forward charge including both conversions is bounded by

$
 N((17P+15)(25P+4)+1+H(t,A)+6R+1+\tau)+2+2xf .
$

Here $r$ expands **SlotGates.routeBudget**. The conversion uses a wire permutation and masked bit updates with a per-bit Boolean proof. This is an explicit charge for a fixed unitary in **Shared.Circuit**. Emitting and certifying a stream of elementary gate tokens for that unitary remains a separate obligation.

[WideTurnTime](WideTurnTime.lean) proves polynomiality of the charge and the actual query count for varying widths, clocks, command counts, capacities and tariffs, allowing arbitrary choices of the query bit. [WideTurnSpace](WideTurnSpace.lean) proves a bound including the extra detector wires. [WideJoin](WideJoin.lean) proves **Board.covers_step** and **Board.common_space**, so one allocation suffices for both implementations. In particular, with $l$ detector wires before its answer bit, $k$ spare bits, and $Z$ the scratch allocation, one may take

$
\begin{aligned}
 b &= A+J+2R+3,\\
 Z &= b+(1+R+b+3)+2(1+R)+h(J+R+2)+3r+2+e+3+k,\\
 M_0 &= P+R+(w+1)+1+F+h(J+R+2)+2qe+Z+1,\\
 M_1 &= (l+1)+P+(M_0+P+3)+(P+1)+2tA+H(t,A).
\end{aligned}
$

$M_1$ bounds step space. **Board.linkedSpace** adds $A^3+1$ for the private setup to this expression. The length $l$ is **Board.reserve**, including the digest bank and all detector workspace. **Wide.Coherent.common_filter** proves the filtered superposition identity on this very layout.

## Follow-up on the compact implementation

[Coherent adaptive dispatch](Coherent.md) now proves pointwise agreement for the initialized compact monitor, including history-dependent steps, tests, the terminal phase and inverse passes. It bounds the actual forward and inverse selector gates. The outstanding work is to synthesize and charge all selected operations and generate the five compact blocks uniformly. The full binary bounds above still concern the compatibility schedule.

The resource suite can be checked from the repository root with `sh Lean/MultiTarget/check.sh --resources`. The independent accounting tests run with `python3 -B Lean/MultiTarget/resources/test_count.py`.
