# Bit-length bounds for the adaptive compiler

[Work-wire compiler and measured costs](Wide.md) gives the latest status. The complete adaptive binary compiler now runs on the new layout with its original bank. The compact readout covers every probe and the final test. The remaining work concerns compact adaptive steps and their binary generation.

[Focus.preservation](ReaderFive.lean) supplies one uniform schedule for every fixed profile and adaptive source family. Its polynomial coefficients can depend on the profile. The stronger contract in [BitContract.lean](BitContract.lean) requires an explicit polynomial for the generator and wire count. **The existing five-reader implementation still loads the exhaustive oracle bank. A complete adaptive implementation satisfying the stronger contract remains open.**

[Adaptive compilation and private addresses](Packed.md) proves a new constraint on this plan. The original sparse frame forces at least $2^{127}$ instructions for a particular one-opcode Frodo-640 detector. A different wire placement implements that probe with at most 3,760,427 operations, including the digest loader. The original lower bound and the new upper bound use the same source and packet.

## What the full schedule must pay

For a schedule $b$, `Certified` requires both the original `MatrixOracle.Corresponds` at every source index and `Paid` for that same schedule. Given a list of natural coefficients $c_0,\ldots,c_d$, let $G(S)=\sum_i c_iS^i$. The coefficients are supplied once for a varying-profile family.

The size $S$ in `lengths_only` is the sum of the index, source work width, public input bits, matrix cache bits, challenge count, draw bits, matrix row count, row price, row address width, extension-field width, port width, probe budget $t$ and $2(2t+1)$. The last term bounds the single and amplified windows. Every term expands into serialized lengths or public counts. `scale_poly` proves polynomiality when these dimensions vary together.

The following six quantities must each fit $G(S)$.

| Quantity | What it includes |
| --- | --- |
| Setup time and setup space | Generation of user count, challenge count, source clock and amplification window |
| Emission time and emission space | The description machine, width generator and clock generator, including their control states, input and output storage |
| Target clock and work width | The actual description clock and the number of work wires before the answer bit |

[BitMachines.lean](BitMachines.lean) reduces these six checks to bounds on the states and steps of six finite machines. If each machine has at most $G(S)$ states and takes at most $G(S)$ steps, the proof supplies the explicit replacement polynomial

$$
54+74S+32S^2+(96+6S)G(S).
$$

The [binary schedule](BitStreaming.md) has a separate instruction clock and writes one bit per writing step. Its replacement polynomial is $24+56S+32S^2+27G(S)$. Both formulas are allowances for the six implementation counters in the resource bill. The full time and space bounds also charge primitive work and storage.

The unary width generator pays for each emitted wire. A description symbol takes at most $23+2p$ bits for port width $p$. The reverse implication, `necessary`, rules out hiding a large finite lookup table in the control states.

[Bill.time and Bill.space](BitBudget.lean) are explicit arithmetic expressions. `exact_cost` identifies them with the existing schedule accounting. `execution` bounds the actual machine run and allocation for each public input, oracle, draw and private seed. The closed upper bounds are obtained by substituting $G(S)$ for the six implementation counters and $S$ for the remaining lengths and counts in `Bill.upper`. In particular, a private query at call limit $Q$ and field width $m$ costs at most

$$
H(Q,m)=4Q(6m^3+2m^2+3m)+m
$$

primitive gates. The coefficient seed uses $2Qm$ bits and is shared across all traversals. `Instance.varying` uses the same coefficients at every index and permits changes of profile. It bounds resources given these inequalities. It does not construct a common generator for different profiles. All concrete Frodo profiles together form a finite set, so even a single polynomial can have an unacceptable coefficient. Inspecting the coefficients remains essential.

## Where the exhaustive cost enters

For $k$ public-key bits, $f$ private reply bits, $z$ salt bits, $b$ ciphertext-body bits and $e$ expansion-seed bits, the number of private addresses is

$$
D=2^k+2^{2f+z}+2^{b+z+f}.
$$

[BitLegacy.lean](BitLegacy.lean) proves that the complete bank uses $2^{e+1}(512n+1025)+Df$ bits, where $n$ is the matrix dimension. For standard Frodo-640 the exact total is

$$
2^{257}\cdot328705+(2^{76928}+2^{512}+2^{78144})\cdot128.
$$

The printed private calls imply $2D\le 10g+7$ with generator clock $g$. Thus `excludes` rejects a proposed budget whenever $10G(S)+7<2D$. This lower bound uses the actual parsed five-reader output, even if all local work were free.

## What it costs to print just one digest

[BitAlphabet.lean](BitAlphabet.lean) proves a second obstruction. A machine with $s$ control states has at most $9s$ distinct output symbols across all its runs. The two tape heads each read a bit or a blank. For the existing atomic token format, [obstruction](BitTemplate.lean) proves

$$
9s\ge 2^{128+8nd},
$$

where $n$ is the matrix dimension and $d$ is the coefficient width. This applies even to a printer that emits just the current projected loader for **one** arbitrary public key. Its swap instruction contains that entire key. This is a lower bound for a particular output representation and instruction sequence. It makes no claim about the minimum cost of any equivalent program.

The [binary printer](BitPrint.lean) has a different output type. It prints a fixed-width bit encoding of exactly the same tokens, with one bit emitted per writing transition. [Injectivity](BitEncoding.lean) and the machine's deterministic output identify the unique token stream and its parsed semantics. The [machine](BitSerial.lean) skips a unary index, writes the fixed parts of the description and copies the public-key input twice, restoring the read head each time. The same control works for every public key and index at the chosen profile and work width.

Write $P$ for the port width, $f$ for the digest length and $k$ for the public-key length. [BitConcrete.lean](BitConcrete.lean) proves the following exact counts.

| Quantity | General | Standard Frodo-640 |
| --- | --- | --- |
| Tokens $L$ | $(f^2+17f+52)/2$ | 9,306 |
| Bits per token | $23+2P$ | 815,261 |
| Control states $M$ | $L(23+2P)+2k$ | 7,586,972,722 |
| Generator steps at unary index $i$ | $i+M$ | $i+7{,}586{,}972{,}722$ |

The machine space formula gives $11i+9M+3k+10$ bits. The actual loader uses $f+8$ instructions including two private calls. Its physical price at query limit $Q$ is at most $f+2(25P+4)+4+2H(Q,m)+1$. The printer cost remains high because every token, including each cursor movement, reserves two full headers. The [binary scheduler and compact printers](BitStreaming.md) extend this result to general record streams and varying lists of keys. A compact command sequence for the digest block costs $uk+2(f+8)$ bits for $u$ users.

## Circuits and integration

| Component | Implemented bound and scope |
| --- | --- |
| [Port access](BitPin.lean) | A single CNOT copies a response bit into a work wire. The existing exhaustive loader now uses one instruction per bit and eight per address. |
| [Controlled queries](BitPort.lean) | For $r\ge2$ response bits the real parser and port circuit use two calls and $4r+2(r\bmod 2)$ Toffolis. The answer can be dirty and the enable can be coherent. |
| [Projected loading](BitDemand.lean) | Any ordered list of $a$ requested bits over $d$ distinct addresses costs $a+8d$ instructions and $2d$ calls. Duplicates and arbitrary placement are allowed. The loader starts on a clean register. |
| [User digests](BitDigest.lean) | For $u$ users with $d$ distinct public keys the loader allocates $uf$ bits and emits $uf+8d$ instructions. Both fallback and derived replies use the loaded digest. The proof compares the resulting swap to the original board operation. |
| [Adaptive predicates](BitAdaptive.lean) | Each supplied load or match key is tested directly with four work wires, including the destination. A derived test uses at most 37 instructions and eight private calls, including erasure. [Projected execution](BitSparseStage.lean) preserves the already fetched bits. |
| [History writes](BitRecordSave.lean) | A transposition of the blank record with a supplied $b$-bit word uses at most $78(11b+6)$ gates and $12b+12$ temporary bits. It also acts correctly when the record already contains data. |
| [Selection](BitRecordSelect.lean) | The explicit wire order avoids an address ranking table. The two typed sweeps charge $32(s+2)\,\mathrm{genCalls}$ generator calls and $8(s+2)$ shared expansions for $s$ slots. Other orders need a verified conversion. |
| [Response](BitAddress.lean) | Four measured private queries include both inverse calls, with at most $6m$ additional primitive gates per address for selection and cleanup. Inputs are routed binary fields. The response processor is a typed reversible circuit. |
| [Sparse frame](BitSparseLayout.lean) | At source clock $q$ the packed table uses $(4q+2)(2f+z+e+2)$ bits. A reachability proof covers intermediate steps. [Direct actions](BitSparseActions.lean) include observations. [The staged query](BitSparseReadCost.lean) charges both directions of a supplied address conversion. |

For standard Frodo-640, [standard640](BitSparseCost.lean) gives $770(4q+2)$ table bits. Including ports, history and the answer, the frame uses $409546+w+q(820118+2w)+k$ bits for source work width $w$ and scratch allowance $k$. A projected bank is additional. These are component costs. The large per-step history term remains visible.

## Baseline obligations for the compact path

[BitSparse.corresponds](BitSparseBlocks.lean) and [BitSparse.run_limits](BitEnd.lean) reduce the joint goal to three concrete obligations. [BitSparse.output_limits](BitOutcome.lean) gives equality of the actual generated machine output and the source test for every public input, table and mode, together with the limits, under the same assumptions.

1. The [measured query](RoutePacked.lean) has concrete input and output conversion. [Its cost](RoutePackedCost.lean) includes an exponential frame factor. The [address-preserving core](RoutePackedHold.lean) requires staged input wires. Maintain those wires across all source commands and prove adaptive tick agreement, including the response and selection paths.
2. The [controller and detector](PackedEvalJoin.lean) have a conditional composition proof. Implement the remaining preparation from private data and recorded decisions on a shared work-wire layout. [The original frame](PackedBarrier.lean) cannot deliver the desired concrete efficiency. [The replacement](PackedShadowColumn.lean) handles transform probes for every salt. [Initialization](PackedShadowBoot.lean) on that layout is verified separately.
3. The [binary compiler](PackedPrintSparse.lean) produces a schedule, width and clock from five reader layers. Instantiate those layers for the revised representation and prove the [component bounds](PackedPrintUniform.lean). A transition-level parser would also be needed for a tariff measured in individual decoder transitions.

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root for the resource proofs and audits. Run `python3 -B Lean/MultiTarget/resources/test_count.py` for the independent accounting regression tests.
