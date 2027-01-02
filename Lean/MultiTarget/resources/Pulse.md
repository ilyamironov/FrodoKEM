# Full adaptive monitor

[PulseFull.lean](PulseFull.lean) defines `full` in `Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch`. It compiles every [source opcode](UniformSource.lean) to the existing finite alphabet. The compiler uses the public packet including the registered matrix rows. The same tape works for every choice of the private tape and shared oracle completion.

## What Lean proves

Fix a profile, an order on derivation addresses, a `Source.Family` and the existing `Sizes` generators, with nonzero user and challenge counts at every index. The work width, public inputs, opcodes, source clock, user count and challenge count can vary with the index.

| Theorem | Conclusion | Additional input |
| --- | --- | --- |
| [full_checked, full_monitor](PulseFull.lean) | The emitted blocks implement the source tree. Parsing their serialization gives `Monitor.Corresponds` at every size. | None |
| [full_machine, full_game](PulseFull.lean) | For each size a physical description machine satisfies `MatrixOracle.Corresponds`. The two source readouts equal the machine outputs pointwise. | None |
| [full_execution, full_priced, full_ports](PulseFull.lean) | Polynomial wire and token counts, polynomial execution time and space, per-draw bounds and exact port counts. | The execution cost starts with the gate tape available. |
| [full_specialized](PulseResources.lean) | A separate printer at each size has polynomial charged time including printing. All space charges outside the control states are polynomial. Total space grows at least exponentially. | None |
| [Focus.readers, Focus.emitted](ReaderFive.lean) | The five indexed programs generate exactly the existing gate tape. The parser recovers the same physical monitor for every public input and matrix oracle. | None |
| [Focus.preservation](ReaderFive.lean) | One schedule satisfies `MatrixOracle.Corresponds` for every index and has polynomial total time and space for both the single pass and the standard amplified run. | None |
| [Focus.priced, Focus.ports, Focus.all_draws](ReaderPrices.lean) | Pointwise charges include generation, execution, setup and primitive costs. The source and compiled resources are polynomial for any amplification window $L$ with polynomial $2^L$. | A polynomial bound on $2^L$ for the general window |

The public assumptions above are common to all five programs. In particular, `Focus.readers a sz` produces the `Indexing a sz` argument of [indexed_preservation](PulseLookup.lean). The caller supplies no gate tables, resource ceiling or local gate readers.

## Construction

Write $t$ for the source clock. The compiler reserves $2t$ record positions and $2t$ probes, and sweeps $4t$ ticks per pass. The [dispatcher](DispatchAdaptive.lean) tracks cursor instructions, skip, conditional loads, challenge history, ciphertext editing, allowed and denied requests, response lookup and the separate phases of a transform. [Replay](PulseCheck.lean) follows the recorded outcomes to identify the active operation and record position. For example, an allowed submission can require selection, a probe, a reply record and restoration. A skipped opcode consumes no such steps.

Each tick visits a polynomial number of [numbered alternatives](PulseOrdinal.lean). For each one, the [guard](PulseMount.lean) computes a single enable bit. The [controlled circuit](PulseSwitch.lean) executes the corresponding gates and reverses the guard. [Row invariance](PulseMux.lean) ensures that other alternatives leave the row alone. This matters for arbitrary superpositions and for records which already contain data. The [tick theorem](PulseProgram.lean) connects those rows to the adaptive source. The [column theorem](PulseFamily.lean) handles padding from the actual tree height to the common physical layout.

The [readout](StageTests.lean) stages the necessary input bits on this same layout and runs reversible tests for each probe and the final event. [Stage.checked](StageChecked.lean) combines loading, ticks, coherent controls and readout. The [fixed-profile gate tables](DispatchAdaptiveFixed.lean) are placed on the growing register bank by [explicit wire maps](DispatchAdaptivePlace.lean). The constants can be enormous. The launch fetches whole finite oracle tables, and [record writes](PulseSave.lean) enumerate a finite payload containing the fetched bits and database. The polynomial statements hold with the profile fixed and give no practical estimate as the profile grows.

## Cost accounting

[StageCosts.lean](StageCosts.lean) bounds the serialized program, parsing, setup, public input and matrix cache, local gates, reversible private evaluation, seed storage, scratch, reflections and amplification. The numeric inequalities hold for every iteration draw. The [port counts](StageQueries.lean) include $u\,p.n$ matrix row loads priced at $\mathrm{rowPrice}(p)$ each. The launch makes exactly `Circuit.privateReads p` private calls and `Circuit.expansionReads p` shared calls per unamplified pass. Subsequent ticks and tests are local. These are prices in the shared-oracle model.

The [specialized printer](PulseClock.lean) stores a table indexed by the entire input and the chosen size. A common input scan and a bound on output per transition give [polynomial charged runtime](PulseTimed.lean), even including the clock printer. The [space identity](PulseDiagonalSpace.lean) separates the three machines' state counts from the remaining terms of `MatrixOracle.space`. The [finite buffer](PulsePoint.lean) alone admits at least $2^n$ states at index $n$. [cost_partition](PulseResources.lean) retains that charge. The lower bound applies to this printer. It gives no lower bound for other printers of the same tape.

## Uniform generation

The [indexed printer](StreamRouted.lean) implements the outer loops. It uses the source's actual clock, generates the [register width and output address](PulseWidth.lean), and emits the [initial loader](StageStart.lean). There are machines to retrieve [source opcodes](StreamOpcode.lean) and [public or cached bits](StreamPacket.lean), generate the [alternative count](PulseOrdinalGen.lean), visit [each numbered alternative](PulseCases.lean) and [serialize an indexed list of gates](PulseEmit.lean).

The input to [each reader](ReaderEngine.lean) consists of the serialized packet and the live loop registers. A reader computes both the list length and the opcode, header literal and three wire fields at an arbitrary position. Out-of-range positions give the serializer’s default gate. The interface is uniform across all family indices.

| Reader | Registers used by the local compiler | Emission |
| --- | --- | --- |
| `boot` | Tick, numbered alternative | Boot guard, controlled body, inverse guard |
| `pre` | Probe, tick, numbered alternative | Pre-probe guard, controlled body, inverse guard |
| `post` | Probe, tick, numbered alternative | Post-probe guard, controlled body, inverse guard |
| `probe` | Probe | Indexed detector |
| `finalTest` | None | Final detector |

[Rank](ReaderRank.lean) gives the compiler and its readers the same enumeration of growing wire banks. [Window access](ReaderPublic.lean) decodes keys, fallback values, challenges and cached matrices at computed offsets. [Digest selection](ReaderOwner.lean) uses the first matching user in public order. The [width plan](ReaderBudget.lean) uses a polynomial envelope whose coefficients depend on the profile and the fixed block library. It generates the width from the actual user count, challenge count, work width and clock.

[The guard reader](ReaderGuard.lean) composes [public staging](ReaderFront.lean), [initialization](ReaderSetup.lean), [opcode transitions](ReaderGuardAdvance.lean) and [terminal readout](ReaderGuardDetector.lean). It uses the actual source program and its remaining suffix length at each step. Variable-length sublists are located by prefix sums. [Expression readers](ReaderExpr.lean) track the temporary addresses of each reversible Boolean computation. [Layer mounting](ReaderLayersMount.lean) connects these to the physical register layout.

[The instruction reader](ReaderLeaf.lean) covers local gates, observations, selections and reply saves as well as the fixed-profile blocks. [Control expansion](ReaderControl.lean) reads the operands of each emitted elementary gate and accounts for the inverse guard. Each of these operations uses the same machine cost model as the outer printer.

## Concrete costs

The [bit-length analysis](BitLengths.md) gives the exact size of the exhaustive bank and separates the new projected circuits from the existing full adaptive schedule. Both the bitwise and batched loaders below use the new one-CNOT capture. [boot_exact](MatPhysicalSize.lean) counts one capture for each bit and eight instructions for each distinct address in the batched loader.

### Oracle calls

[Focus.batched_ports](ReaderPrices.lean) counts the calls in the parsed output of the uniform generator. Each pass makes exactly two calls per private address and two per shared expansion address. The [loader](MatFetchAll.lean) reads the whole row, copies its bits into the existing bank, then repeats the XOR query to clear the reply. The destination wires can be interleaved arbitrarily. The public matrix cache has separate setup costs.

| Profile | Private calls per address before | After | Shared calls per address before | After |
| --- | ---: | ---: | ---: | ---: |
| 640 | 256 | 2 | 657,410 | 2 |
| 976 | 384 | 2 | 1,001,474 | 2 |
| 1344 | 512 | 2 | 1,378,306 | 2 |

The shared answer has a tag and space for both noise vectors, giving $1+16(16n+16n+64)$ bits at matrix dimension $n$. [row_factors and bitwise_price](MatPhysicalCost.lean) give the widths and the exact comparison at arbitrary oracle prices. [bitwise_length](MatPhysicalSize.lean) also tracks local instructions. A row of $b$ bits saves $8(b-1)$ instructions, comprising $2(b-1)$ queries and $6(b-1)$ control operations. The bit captures are unchanged. These ratios apply to query counts. The full program still pays for captures, matrix setup, generation and later operations.

### Preparation formulas

Let $s$ be the total number of fetched bits and $b$ the private row width. The former preparation circuit compared all $s$ bits against each of $2^s$ assignments for every load or match output. The [direct circuit](StageKeys.lean) checks at most two private rows. Public comparisons become constants. For a derived response with candidate digest $d$, the first test checks that the selected public key hashes to $d$. Only then can the second test matter, so its address can use $d$ directly. Both tests read wires in the saved bank and incur zero extra oracle queries. Each three-input lookup table compares two row bits with their expected values and combines the result with the running equality flag.

| Profile | Lookup-table nodes for one row test | Maximum for a load output | Maximum for a match output |
| --- | ---: | ---: | ---: |
| 640 | 64 | 129 | 64 |
| 976 | 96 | 193 | 96 |
| 1344 | 128 | 257 | 128 |

[loadExpr_primitives and matchExpr_primitives](StageKeys.lean) also bound the reversible compilation of a single output. The following charges include the output copy and uncomputation. A complete guard can use the layer more than once and can add controls.

| Profile | Load output, at most $18b+21$ primitive gates | Match output, at most $9b+3$ primitive gates |
| --- | ---: | ---: |
| 640 | 2,325 | 1,155 |
| 976 | 3,477 | 1,731 |
| 1344 | 4,629 | 2,307 |

Write $E=b/2$ for the cost of a row test, $R$ for the field cardinality, $C$ for the number of source ciphertexts and $D$ for the number of derivation addresses. For $u$ users and $c$ challenges per user, [prepareFormula_total](StageFormula.lean) gives the exact total number of lookup-table nodes

$$
uC\bigl(RE+DR^2(2E+1)\bigr)+ucRE+|\mathrm{Header}|+1.
$$

The filtered one-hot header tests contribute one term per header across all flag outputs. The free-message test contributes one node. [stage_budget](StageDevice.lean) uses this total for scratch allocation and the declared gate budget. Output wires are charged separately. The aggregate formula counts Boolean lookup-table nodes before reversible lowering.

### Generator control

The [fixed library](DispatchAdaptiveFixed.lean) and [board reader](ReaderLeafFixed.lean) use operation descriptors. The library takes its width and price maxima over those descriptors. A derived response needs only the ciphertext, selected public key and candidate message. A fallback response needs the ciphertext and selected fallback value. [keyOf_ok](DispatchAdaptivePlace.lean) checks the action against the source operation.

Let $P$ and $S$ be the cardinalities of the public key and salt types. The following counts describe the alternatives at each selection point. They exclude the internal states of each alternative.

| Selection | Previous alternatives | Current alternatives |
| --- | ---: | ---: |
| [Board including absent operation](DispatchAdaptiveFixed.lean) | $1+(6+R^2)^{2^s}$ | $7+R+CR+CPR$ |
| [Load predicate](StageKeys.lean) | $2^{2^s}$ | $2+PR+PR^3S$ |
| [Match predicate](StageKeys.lean) | $2^{2^s}$ | $2+PR$ |

The [branch clocks](ReaderObsCore.lean) charge the test plus the maximum continuation time. The [simulation bound](StreamSim.lean) is now $60{,}000(B+1)^2$ per step, down from $200{,}000(B+1)^2$. These are tighter upper bounds. The machine still includes the control states of all alternatives, and the profile-dependent constants remain large.

## Reproduction

Run `sh Lean/MultiTarget/check.sh --resources` from the repository root. The [release statement checks](../../Tests/claims/resources.txt) cover the serialization, cost identities, pointwise lower bound and printer linkage. The [axiom report](../ResourcesAudit.lean) includes the five-reader construction and the end-to-end cost and correspondence statements.
