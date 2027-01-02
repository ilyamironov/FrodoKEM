# Compact adaptive reader compiler

See [Bitwise address compiler](Wiring.md) for the smaller dispatch, lower bounds on the original physical placement, and the new detector circuit. The static-control limit below applies to the original Series printer.

The opcode reader is complete. The private-port monitor now consumes every variable reader block from one public binary stream. The interpreter has a common physical register layout. Its leaf operations still need concrete gate lists and a uniform printer. There is also a large finite-control cost in this implementation.

## What Lean checks

All names below are under `Frodo.Security.SeedOnly.UniformGate`. The input is a public `Source.Family`, its size generators, and positive user and challenge counts at every index. The language includes observations, literal decapsulation, conditional loads, challenge handling, and submission of the current ciphertext latch. The theorem includes a zero source clock.

| Result | What it establishes |
| --- | --- |
| `PublicGen.Selector.opcodeRows` in PublicOpcode.lean | Supplies every row previously required by `OpcodeRows`. The public replay computes the remaining length, state transitions, time latch and instruction output. |
| `PublicGen.Selector.pair_eq` in PublicOpcodeRead.lean | The forward and reverse machines recover the reference programs for every boot, pre and post tick. |
| `PublicGen.Prepare.fetch_eq` in PublicReaderFetch.lean | Preparation, address and decision recover the whole probe or terminal row. Preparation combines the public loader, replay controller and reversible transform. |
| `PublicGen.Series.from_packet` in PublicSequence.lean | One finite machine starts with a blank work tape, reads the unary index and the public packet with registered matrices, and prints the reader blocks. Its clock and space are polynomial at fixed profile. |
| `PublicGen.Series.table_eq` in PublicDirectoryRead.lean | Splitting that output at aligned trailers and looking up each row recovers all the images. The key list covers every address exactly once. |
| `Free.Compact.run_eq` in PublicCompact.lean | The monitor uses the decoded images. Its assembly script equals the previously verified private-port script, including the interpreter. |
| `Free.Compact.corresponds` and `short_eq` | The result satisfies `MatrixOracle.Monitor.Corresponds` and the short-seed game equality. The generator has no private tape argument. |
| `Free.Compact.preservation` in PublicCompactCost.lean | The source and the combined reader and mixed execution accounts have polynomial time and space for polynomial amplification and query and local tariffs. |

## Common register

The map in PublicPlacement.lean and PublicRegister.lean concatenates the selector, per-user digest bank, three private ports, shared scan, address, instruction wires, row buffer and the sparse work and detector registers. It uses the public and private address encodings from UniformPorts.lean. Only wire indices are enumerated for the instruction field. The map XORs the encoded initial word into the work bits, leaving the permanent header and a spare bit clear. It reuses the detector output wire for all observations. The injection concerns basis states and does not assume a probability distribution or a private tape.

| Lean declaration in `Free.Compact` | Result |
| --- | --- |
| `placeWidth_eq`, `placeWidth_gen` | The unary width machine generates the exact `indexedBits` count. The target adds the permanent header and one work bit. |
| `placement_good` | The width printer has polynomial control size and clock when the public inputs satisfy `Stable`. |
| `register_start` | The physical all-zero initialization represents the actual script start. |
| `register_event`, `register_probe` | One physical bit equals each requested predicate on every encoded basis state. |

## Bit lengths and costs

Let u and c be the user count and challenge capacity, w the source work width, and q the source clock. These are unary public sizes. There are P = (1 + 4q)4q phase and tick pairs and D = 2q + 1 detector tests. The stream has exactly K = 1 + 2P + 3D blocks. At q = 0 these consist of startup and the three terminal blocks. A row key occupies at most 6q + 8 bits.

For a board with v wires and an operation bound t, the word cap is

```
G(v,t) = (3v + 6)(t + 1)(23 + 2h)
```

where h is the header width. Use the corresponding cap for each block. PublicOutputPolynomial.lean gives the following symbolic polynomial in the dimensions from PublicGenWidth.lean.

```
B = G(startupWidth, h) + 2P G(selector(2q), sweep)
    + D [G(detector, ops) + G(detector, 78 costA) + G(detector, 78 costC)]
```

`Series.words_le` bounds the actual output by B. The aligned splitter charges at most 9B units. The explicit bit traversal permits a full search for each key. With L = 6q + 8, the allowance is KL + K[1 + 16(L + 1)K + 4B]. A decoder with cap g has slot length s = 23 + 2h + 3v + 5 + g + 1. The per-block time allowance is 4gs and the storage allowance is gs. These are the repository's bit operation and storage accounts. Only the printer comes with a transducer implementing the entire stage.

Take m at least one and at least u, c, w, q and all ten named widths in `Expr.Covers`. These include the encoded frame, latch, reply, header, addresses, seed, field, output and salt. The following loose scalar bounds follow by evaluating the nonnegative multivariate polynomials at all ones and using their total degree.

| Quantity | Lean bound |
| --- | --- |
| Emitted bits | 771507843803455619250 × m^23 |
| Splitting, all key searches and decoding, time | 59522434782328236572776638576828219571200 × m^44 |
| Same stages, storage | 14880608695582059107511921868297232353864 × m^44 |

The proofs are `Series.output_length` and `Series.parsed_power`. The exponents apply to these specific stages. They give no exponent for generating the bits or running the entire physical circuit.

For execution let V = (1 + 8q)4q. `Free.Compact.exact_calls` and `exact_queries` give the following per pass, including repeated visits.

```
private  = V(4u + 10) + (8q + 2)(2u + 2)
shared   = V(16q + 10)
depth    = (2r + 1) private
seedBits = 2 depth a
rate     = 4 depth (6a³ + 2a² + 3a) + a
```

Here r bounds the amplification index and a is the private address width. `Free.Compact.charged` and `live` add generation, splitting, directory access, parsing, matrix setup, finite private primitive costs and the assembly account of Free.md. The sum conservatively charges indexed printing as well as the combined printer and allows all indexed workspaces to coexist. The private primitive price replaces the local charge at each private call. The shared tariff x and fixed-unitary tariff y are still supplied. `PublicGen.Envelope.indexed_poly` separately allows the profile dimensions and bit lengths to vary in the row and mixed execution costs, excluding the packet-dependent generation cost.

## Limits of the result

**The current finite control is enormous.** `OpcodeSize.printer` in PublicOpcodeSize.lean proves that the actual combined machine has at least 2^b + 1 states where b = (8n + 64)d + 8 saltBytes is the encoded ciphertext length. The source alphabet includes every ciphertext as an operand of a single literal decapsulation opcode. The branching machine allocates a separate state for each possible result, including unreachable results. The repository counts states in space. PublicCompactFloor.lean checks the standard-profile exponents 78,016, 126,336 and 173,568. This is a lower bound on static control size. It says nothing about the number of executed transitions. The finite set of profiles permits fixed-profile polynomial theorems with these constants. A scalable generator would keep literal data on a tape and branch on small tags.

**The physical target remains conditional.** The reader stream contains individually framed blocks of several widths. `MatrixOracle.Schedule` requires a single token listing on a common register. PublicLower.lean lowers sequences and adjoints in both the private and shared program trees. PublicLowerScript.lean places the resulting lists into startup, probe and final segments and proves parser correctness given local implementations. PublicPhysical.lean proves `Free.Compact.physical` and `physical_preservation` under `Free.Compact.Certificate`.

PublicPlaced.lean constructs `placedCertificate` using this common register and its verified width generator. It uses `Uniform.withClock` to print a polynomial upper bound for the token machine clock without changing the machine. The sharper conditional theorems `placed_corresponds` and `placed_preservation` still need two inputs. One is an expansion of the actual fixed and oracle leaves satisfying `Implements`. The other is a single uniform token printer for that expansion. In particular the selector surround operations, coherent choices, address changes, guarded writes, shared scan and their cleanup still need those gate implementations. The mixed tariff y does not prove these gates have polynomial elementary cost. The older wide-bank theorem concerns a different compiler.

## Rechecking

Run `sh Lean/MultiTarget/check.sh --resources` in the repository with its pinned Lean dependencies. The manifest, axiom audit and release claims include the compact reader modules.
