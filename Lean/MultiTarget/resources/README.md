# What does the CPA distinguisher cost?

The reductions compare a chosen-ciphertext attack on the KEM with a particular chosen-plaintext test of the encryption scheme. To apply a resource-limited CPA guarantee, check that it covers **that test**, including access to the public setup. The cost varies with the source program even at fixed query counts.

| Test in the [paper](../FrodoKEM-CCA-CPA-theorems.pdf) | Lean theorem | What ties the cost to the game? |
| --- | --- | --- |
| [Post-lane operation on the common register](LanePost.md) | [Certificate](LanePost.lean), [cost](LaneBudget.lean), [assembly](LaneSave.lean) | The guarded `.lanePost` restores temporary wires and makes four private calls. The original-width assembly now requires six other engines. |
| [Selection and reply saving at original width](OriginalSelection.md) | [Selection](LowVerified.lean), [reply writer](LowSaveVerified.lean), [combined theorem](LowSaveBody.lean) | Both instructions have uniform elementary printers. This earlier composition takes seven engines. The post-lane construction above supplies one of them. |
| [Five physical printers](BodyPrinters.md) | [Original schedule](MonitorLegacy.lean), [bitwise assembly](MonitorFive.lean), [cost](MonitorPrice.lean), [kernel condition](MonitorKernel.lean) | Original correspondence holds with the exhaustive bank. The bitwise monitor has a concrete T and cursor circuit. The full compact language still needs the remaining elementary gates and a printer for them. |
| [Full adaptive assembly](AdaptiveAssembly.md) | [Parsed program](JoinFrameVerified.lean), [source columns](OpcodeLiveCorrect.lean), [monitor cost](JoinFrameBudget.lean) | On the padded common register, the selection gates compose with 24 raw queries and 25 public local unitaries. The proof covers all opcodes. Elementary implementations of the local unitaries remain open. |
| [Flat adaptive selection](FlatSelect.md) | [Verified printer](FlatVerified.lean), [live comparison](FlatLiveCompare.lean), [cost](FlatBudget.lean) | A single physical listing for `.select` on the padded register, with both controls on the history write, cleanup and agreement with the [reference stage](SelectInstruction.md) on live superpositions. |
| [Elementary slot marking](Mark.md) | [Circuit](MarkCircuit.lean), [verification and costs](MarkVerified.lean), [profile bounds](MarkConcrete.lean) | X, CNOT and Toffoli gates with a uniform binary printer for the marker’s operand layout. |
| [Marker on the common register](MarkRouting.md) | [Main results](RouteVerified.lean), [scan](RouteRow.lean), [printer costs](RouteInvoice.lean) | Reads the actual packed operands, XORs the slot flag and restores the clean prefix in both modes. |
| [Seed transfer and sparse scan](Feed.md) | [Transfer](FeedVerified.lean), [full traversal](FeedComplete.lean), [resources](FeedScanBudget.lean) | A flat binary printer emits both transfers, both expansion queries and the routed marker at each slot. |
| [Public-key presentation](Present.md) | [Circuit and correctness](PresentVerified.lean), [fetch boundaries](PresentFetch.lean), [printer costs](PresentInvoice.lean) | Swaps exactly two private addresses and restores the shared workspace. Uses only X, CNOT and Toffoli gates. |
| [Digest copy and private fetch loop](Collect.md) | [Copy](CollectVerified.lean), [digest pass](CollectComplete.lean), [scan composition](CollectScan.lean) | A CNOT per digest bit. The complete printer interleaves two presentations and two private queries with each copy. The pass loads and clears the digest bank. |
| [First flagged address](Spread.md) | [Gate proof](SpreadVerified.lean), [printed preparation](SpreadPrepareBudget.lean), [live endpoints](SpreadReach.lean) | CNOT and Toffoli gates XOR the first flagged address into the answer and restore the prefix bits. Both directions include the digest bank and sparse scan. |
| [Bitwise address compiler](Wiring.md) | [Reader](SlimMonitor.lean), [lower bound](AddressScheduleFloor.lean), [detector](AddressDetectorColumn.lean) | Background on literal address swaps and the bitwise extension. |
| [Compact adaptive reader compiler](Opcode.md) | [Free.Compact.corresponds](PublicCompact.lean), [preservation](PublicCompactCost.lean), [printer size](PublicOpcodeSize.lean) | One public binary generator supplies all five readers. The [common register](PublicRegister.lean) and [width generator](PublicPlacementWidth.lean) are verified. The [physical theorem](PublicPlaced.lean) still needs leaf circuits and a uniform token printer. Static control includes a branch for every literal ciphertext. |
| [Public monitor with private queries](Free.md) | [Free.corresponds](FreeMonitor.lean), [Free.short_eq](FreeResult.lean), [Free.charged](FreeCosted.lean) | All adaptive inputs and arbitrary private tapes. Exact query counts and polynomial register and primitive bounds with a separate tariff for fixed gates. |
| [Compact indexed monitor](Synth.md) | [Coherent.Synth.Read.compact](SynthCompact.lean) | Pointwise output law for every shared table and supplied private coefficients, with exact lookup count and a joint register bound. |
| [Shared expansion](Shared.md) | [Shared.experiment](SharedStream.lean), [Shared.joint_eq](SharedGame.lean) | One program for all shared tables. Direct calls and re-encryptions use the same tagged oracle. |
| [Indexed classical test](Indexed.md) | [cca_joint_indexed](IndexJoint.lean), [polynomial](IndexFamily.lean) | The measured test has the lazy test's CPA distribution. It re-encrypts once per user in the queried digest group and performs no re-encryption on decapsulation. |
| [Classical lazy sampling](Lazy.md) | [cca_joint_lazy](LazyJoint.lean), [cca_joint_guarded](LazyGuard.lean) | The cache starts empty. Each variant has a distributional equality and its own condition on the finite address set. |
| [Quantum sparse storage](Sparse.md) | [controller_prefix](SparseController.lean), [support_embedding](SparseWidth.lean) | Every reachable label during a one-pass execution has at most twice the combined probe budget in occupied seed cells. |
| [Preparation](Prep.md) and [branch selection](Dispatch.md) | [packed_compatible](PrepScript.lean), [Schedule.correct](DispatchScript.lean) | The source program prepares the input. A common instruction stream selects gates coherently from the recorded history. |
| [Compiled monitor](MonitorWork.md) and [finite private randomness](Polynomial.md) | [compiledCCA](MonitorCost.lean), [script_preservation](MonitorPoly.lean) | The joint bound and the time and space estimates use the same seeded program for every iteration draw. |
| [Adaptive compiler](Adaptive.md) | [compiledCCA](QGame.lean), [generated_step](QCursorTape.lean) | From the source generator to the typed controller, plus emitted cursor blocks on encoded replies. |
| [Bit-length costs](BitLengths.md) | [Contract](BitContract.lean), [lower bound](BitLegacy.lean), [sparse frame](BitSparseLayout.lean) | Explicit gate and space bounds for replacement circuits. Whole-program certification under the new contract remains open. |
| [Binary schedules](BitStreaming.md) | [Adaptive monitor](BitStreamAdaptive.lean), [pointwise bounds](BitStreamGame.lean), [compact digest loader](BitShortRowsBudget.lean) | The five-reader semantics survive binary printing. The compact digest loader uses a single command sequence for all users. The full monitor still has the exhaustive bank. |
| [Full adaptive monitor](Pulse.md) | [Indexed gate readers and preservation](ReaderFive.lean), [primitive costs](ReaderPrices.lean) | One uniform schedule for the full adaptive source. It includes printing, setup, execution and amplification in the resource bounds. |
| [Structural compiler](Structural.md) | [finite tape](RoutePoint.lean), [charged machine](RouteCharged.lean), [lower bound](RouteLimits.lean) | All adaptive opcodes at each chosen size. [Fixed adaptive programs](RouteFixed.lean), [growing straight-line examples](RouteExample.lean) and [growing measurement histories](DirectUniform.lean) have one polynomial schedule. Exhaustive readout takes exponential space on a growing empty source. |
| [Shared matrix access](MatrixAccess.md) | [matrix law](MatRowLaw.lean), [full monitor](MatEnd.lean), [finite synthesis premise](MatCorresponds.lean) | All opcodes with exact controlled rotations and exhaustive table loading. The [indexed compiler](Pulse.md) uses this matrix port for uniform finite-gate generation. |
| [Physical monitor](Physical.md) | [machine_corresponds](PhysMonitor.lean), [machineCCA](PhysGame.lean), [impossible](PhysWitnessFinal.lean) | A generated schedule for the challenge fragment. Two hidden setups can require different decisions in the full language. |
| [Reversible FrodoPKE](Adaptive.md#reversible-frodopke-arithmetic) | [checked](QCost.lean), [amplitudes](QSelectionGate.lean) | Register-level encryption, cleanup and coherent first-match selection with explicit public generator costs. |
| [Uniform oracle circuits](Uniform.md) | [familyCCA](UniformExecution.lean), [generatedCCA](UniformGame.lean) | The games run two machine-generated programs. The theorem requires [local agreement](UniformBridge.lean) between a measured source and a reversible presentation. Both readouts have polynomial time and space at fixed profile. |
| Classical dense reference, §3 | [cca_joint_resources](ClassicalGame.lean) | The same program occurs under `Safe` and, after erasing charges, in the joint CPA advantage. [profile_resources](ClassicalProfile.lean) proves equality with `profileTest`. |
| Quantum dense reference, §4, both modes | [publicCCA_resources](QuantumJoint.lean) | The CPA term runs [priced](QuantumWire.lean). Its response is a distribution over answers with bounded work and storage counters. [priced_eq](QuantumWire.lean) recovers the original adversary. [pricedBranch_eq](QuantumJoint.lean) holds for each setup and each bit. |

These results account for the CPA term of the reductions. They exclude the selector, the separate one-shift distinguisher and the challenger’s own work. Table 4 still reports the same CCA losses.

## Polynomial preservation

[Polynomial.md](Polynomial.md) states the time and space theorems, the charged operations and the implementation premises. The [indexed test](Indexed.md) maintains the least matching address as public queries arrive. The [scan](Lazy.md) computes the same minimum on demand. The quantum compiler derives one-pass correctness and the pass budget from component programs. The abstract version takes primitive prices as inputs. The [uniform version](Uniform.md) derives costs from a fixed gate alphabet. It requires a generator for the reversible presentation and a proof that its parts implement the source. The [finite compiler](MatHeaderMonitor.lean) supplies both for the challenge and header fragment at fixed public sizes. The [full compiler](MatrixAccess.md) uses a shared public matrix port and exact controlled one-qubit gates. The [tape length proof](MatLength.lean) gives an exponential lower bound for this construction.

## Check the results

From the repository root, run the following with the [pinned dependencies](../../BUILD.md).

```sh
sh Lean/MultiTarget/check.sh --resources
python3 -B Lean/MultiTarget/resources/count.py --profile 976 --users '2^32' --cap '2^64' --coefficients
```

The first command builds the imported packages, compiles the [resource modules](modules.txt) and their local dependencies from source, prints the [axiom reports](../ResourcesAudit.lean), checks [statement and choice sites](../../Tests/claims/resources.txt) and replays the local batch in the kernel. It also runs [independent tests](test_count.py) of the calculator. The second command only needs Python. Use `--all` for all 27 rows. The calculator evaluates the dense reference formulas independently of Lean. It assigns no hardware prices.

## Dense reference costs for Table 4

For FrodoKEM-976 with $u=2^{32}$ users and $c=2^{64}$ slots per user, put $N=uc=2^{96}$. The classical test makes at most $N$ CPA requests and $2^{128}$ public re-encryption attempts. See the [classical work and storage coefficients](Classical.md).

The quantum source has $Q=3\cdot 2^{64}$ active transform queries and at most $d=2^{64}$ attempted decapsulations. Set $t=Q+d$. Here are the worst-path counts, including inverse passes. [Counts.lean](Counts.lean) checks the integer arithmetic and the expansion of the time bound.

| Mode | CPA ciphertexts | Monitor passes | Probe visits | Candidate comparisons before cleanup |
| --- | ---: | ---: | ---: | ---: |
| One pass | $2^{96}$ | 1 | $2^{67}$ | $\le 2^{164}$ |
| Amplified | $2^{96}$ | 24,296,003,999 | $24{,}296{,}003{,}999\cdot 2^{67}$ | $\le 24{,}296{,}003{,}999\cdot 2^{164}$ |

Both modes use the same number of ciphertexts. Amplification draws an iteration index and reuses the ciphertexts throughout. The shared expansion table alone occupies $500{,}736\cdot2^{384}$ bits in the literal representation. This is one reason a claim about a practical time budget requires an implementation argument.

## Quantum work

The two budgets $Q,d$ bound the probe count. [Height.lean](Height.lean) exhibits programs with $Q=d=0$ that require arbitrarily many deferred records in this compiler. The default budget $b$ is the maximum observation depth of the source across all public setups, tables and key lists. A caller may supply any proved bound on observations. The classical result similarly computes a default budget on all source requests.

Choose one work unit. Give every entry in [Front and Rates](QuantumTime.lean) a uniform upper price in that unit, including the inverse and controlled versions where applicable. For one pass put $L=1$. For amplification $L$ is the number of possible draws. Define $p=2L-1$. Let $P,D,M,S,C$ be the alphabets of public keys, digests, messages, salts and ciphertext bodies. The one-time charge $F$ has the following coefficients.

| Operation | Multiplicity |
| --- | ---: |
| Receive public input, build controller, finish and measure | 1 each |
| Draw fallbacks | $u$ |
| Sample digest, prekey and final-hash entries | $\lvert P\rvert$, $\lvert D\rvert\lvert M\rvert\lvert S\rvert$, $\lvert C\rvert\lvert S\rvert\lvert M\rvert$ |
| Draw messages | $2N$ |
| Issue a left-or-right call, sample salt, pad and session key | $N$ each |
| Draw the iteration index | 1 in amplified mode, 0 otherwise |

Include setup access, the public digest inverse, compilation, initial label and any advice processing in the corresponding first-row prices. The left-or-right price includes sending both messages and receiving the body. The challenger encrypts. [Storage.tapes_uniform](Storage.lean) connects uniform bits to the joint private tape law for the standard widths.

Write $k$ for twice the greatest multiplicity of a salt in the slots. It is at most $2N$ even if every salt coincides. Define $V(k)$ as the following price per visit.

$$
V(k)=\mathrm{probePrepare}+\mathrm{reference}
 +2(\mathrm{generate}+k\,\mathrm{compare})+\mathrm{flag}.
$$

Charge local gates, controlled branches, coherent table lookups, addressing, candidate generation, comparison with the retained message vector and the flag update. The factor two pays for cleaning the match scratch. [comparisons_le](QuantumTime.lean) bounds the logical list lengths on arbitrary basis inputs. A coherent implementation must support the worst branch. The mean occupancy used in the advantage estimate does not give such a guarantee.

The total work charged on every draw is at most

$$
F+p\big(\mathrm{prepare}+2tV(2N)+\mathrm{decision}\big)
 +(L-1)\big(\mathrm{hit}+\mathrm{initial}\big).
$$

Here `prepare` includes all pre-probe processing, `decision` includes the final layer and the last two terms price the reflections. [Clock.lean](Clock.lean) records the costs of the actual iteration draw and the actual controller. The bound follows from [the executed trace](../../FrodoSecurity/SecurityProofs/Quantum/RewindWork.lean) for that draw. Replacing a preparation by another that produces the same input vector preserves the success probability by [replace_preparation](QuantumTime.lean).

## Quantum storage and the cost model

For a finite nonempty alphabet $A$, let $w(A)=\lceil\log_2 |A|\rceil$. Use $X$ for the sampled setup, $T$ for the space of expansion tables, $R$ for encryption seeds, $Z$ for the source workspace including lanes, and $\ell$ for the standard message width. Set $a=|D||M||S|$ and $h=b+2d$. The [storage calculation](Storage.lean) uses the following banks.

| Bank | Bits or logical qubits |
| --- | --- |
| Public inputs | $w(X\times T\times P^u\times C^N)$ |
| Independent private tapes | $\ell(u+6N+\lvert P\rvert+a+\lvert C\rvert\lvert S\rvert\lvert M\rvert)$ |
| Iteration draw | $\lceil\log_2 L\rceil$ |
| Reusable coherent register | $\lceil\log_2\Delta\rceil$ |
| Other live storage | `aux` |

The dimension bound is

$$
\Delta=(2t+2)|M||Z|(|R|+1)^a (|Z|+a+1+|M|)^h.
$$

The factors include the flag, a full optional-seed database and the retained records. The [height proof](Height.lean) allows two additional records per attempted decapsulation. [RunCost](QuantumWire.lean) fixes both budgets before sampling the public setup. Include program, advice, indexing, scratch, control, output and any padding for separate physical encodings in `aux`. These are bit widths for a specified layout. They do not estimate a process's resident memory.

**What requires separate evidence for the dense formulas?** The Lean proofs establish operation counts and logical storage under the stated pricing conventions. A price of zero simply omits that resource. To use a gate-limited CPA hypothesis, supply implementations meeting the prices, or analyze a circuit directly. [Dense.md](Dense.md) gives a finite, very large circuit bound using nonuniform exact-real advice and charges for synthesis. Its decomposition is a written proof. For a shared oracle with on-demand private storage, use the [separate bounds and assumptions](Polynomial.md). The proofs give no uniform compiler for arbitrary source strategies or finite-precision error estimates.
