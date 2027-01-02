# Binary schedules and the digest loader

The [full adaptive compiler](BitStreamAdaptive.lean) accepts a binary schedule. The concrete implementation converts all five existing readers, preserves the parsed script and yields the same output for every input, table and mode. **It still constructs the exhaustive oracle bank.** A second implementation gives a much smaller description of the public-key digest loader. The detector and adaptive transition circuits do not yet use that compact format.

## A complete path from bits to the adaptive monitor

1. [BitUnwire](BitUnwire.lean) and [BitDecode](BitDecode.lean) invert the serialized public key, ciphertext body, padded private addresses, shared headers and opcode. The proofs include empty salts. [BitParser](BitParser.lean) checks each reconstructed record against its original bits. For arbitrary input $x$, instruction list $L$ and fuel $g$, **scan succeeds with $L$ exactly when** $x=\operatorname{encode}(L)$ and $|L|\le g$. This accepts the empty stream, rejects truncated or noncanonical records, and preserves the existing semantics of every decoded token list.
2. [BitStream](BitStream.lean) runs the finite printer on the serialized public packet, including registered matrix rows when requested. Its output is passed to the parser. The generator halts and extra steps leave its result unchanged. A separate unary machine supplies the instruction limit $g$. For the converted schedule, [BitTransduce](BitTransduce.lean) simulates each typed transition in $B+1$ binary transitions, where $B=23+2P$ and $P$ is the port width. Control size also grows by $B+1$. The typed time bound remains the instruction clock.
3. [BitStreamAdaptive](BitStreamAdaptive.lean) proves **Corresponds** and observable output equality for the concrete full monitor. [BitStreamGame](BitStreamGame.lean) carries these results to the security proof with the original failure premise. Its `legacyCCA` theorem includes source pricing and fixed-profile polynomial time and space for the single and amplified modes. The pointwise `legacy_bound` theorem gives numerical bounds without a polynomial witness.
4. The new `Printer` interface accepts a binary generator directly. Its proof needs a unary width generator, a unary instruction clock, and a bound on instruction count. [`sparse_output`](BitStreamAdaptive.lean) also needs the sparse local checks and the six machine bounds. The [remaining obligations](BitLengths.md#remaining-obligations) concern generating and proving those adaptive blocks.

[Packed compilation](Packed.md) adds a binary generator that derives the schedule clock and width from five reader layers. The [printer lower bound](PackedBarrierPrint.lean) now applies to every such generator meeting the original sparse checks on the one-transform example.

### What the bounds charge

Let $S$ be the [public size](BitContract.lean) expanded into bit lengths and counts by `lengths_only`. Define $M$ as the maximum of the state counts and runtime bounds of six finite machines at the chosen index. These generate the user count, challenge count, source clock, binary description, target width and target clock. [BitStreamPoint](BitStreamPoint.lean) proves the following pointwise bound using the [bill](BitBudget.lean).

$$
G = 24+56S+32S^2+27M,\qquad
(T,\mathrm{Space})\le
(\mathrm{Bill.upper}(S,G).\mathrm{time},\mathrm{Bill.upper}(S,G).\mathrm{space}).
$$

$G$ bounds six implementation counters. It is **not the total cost**. For example, let $L=2^\ell$ be the number of possible draws and $m$ the extension-field width. At instruction limit $g$ the actual bill uses

$$
Q=(2L-1)(10g+7),\quad
\text{seed bits}=2Qm,\quad
H(Q,m)=4Q(6m^3+2m^2+3m)+m.
$$

The private evaluator costs at most $H(Q,m)$ gates per query. [BitStreamCost](BitStreamCost.lean) also accounts for row fetches, local operations, scratch, retained seed, field tensor and the actual printed and decoded output. The proof uses the corresponding query count for the instruction clock even when the binary printer takes far longer.

The description machines are charged per transition. The binary parser uses a scan tariff. Each record costs four slot scans, twelve record scans and a $23^2$ tag lookup. Since $B\ge529$, the last two terms total at most $13B$. Output length is bounded by printer transitions, so $14$ times the printer bound covers printing and these two terms together. The tariff specifies an accounting model. There is no machine-level timing proof for the implementation of IETF decoding or for Lean's evaluation of lists.

[`measured_family`](BitStreamPoint.lean) gives polynomial time and space for a varying family when both $S$ and $M$ grow polynomially. [`varying`](BitStreamBudget.lean) uses one explicit list of coefficients bounding the machines at every index. These statements allow the profile to vary. They do not supply a single profile-independent generator.

For the existing five-reader implementation, write $D$ for the [number of private addresses](BitLengths.md#where-the-exhaustive-cost-enters) and $T_b$ for the converted printer bound. The checked lower bound `legacy_floor` is

$$
2D(B+1)\ \le\ 10T_b+7(B+1).
$$

Serialization alone therefore leaves the main obstacle in place.

## Compact public-key digests

For $u$ public keys of $k$ bits and $f$-bit replies, [Rows](BitRows.lean) assigns each user a slice of $f$ wires. Repeated keys have separate slices and identical values. The prepared state agrees with the loader that merges equal requests. The circuit uses $u(f+8)$ instructions, including exactly $2u$ private calls per pass. Duplicates do not reduce this count.

Two verified printers feed that circuit.

| Property | Fixed-width records | Compact digest format |
| --- | --- | --- |
| Output | $B$ bits per cursor token | $uk+2(f+8)$ bits total |
| Control | Specialized to $u$ and surplus width $w$ | One prefix copier per profile and index convention |
| Input | Serialized public packet | Same packet, reads the key prefix |
| Decoder | [General parser](BitBankRun.lean) | [Key fields and shared command sequence](BitShortRowsRead.lean) |
| Semantic check | Every loaded row | Same gates and same parsed script |

The [fixed-width implementation](BitRowsExact.lean) emits $R=((uf)^2+5uf)/2+u(6uf+22)+4$ records. Its printer has $RB+2u^2k+2-2u$ control states. The [compact implementation](BitShortCodec.lean) emits each key once followed by the same two-bit commands for every batch. It instantiates the commands in user order, sharing scratch wires. Its decoder can return the gate list directly. The expanded cursor tape is used for the equivalence and price proofs.

[BitShortRowsPrint](BitShortRowsPrint.lean) supports both $u=i$ and $u=i+1$ at unary index $i$. [BitStreamUsers](BitStreamUsers.lean) also runs the copier on the actual unary user count generated by the existing `Sizes` machine. This two-stage result includes an input-copy charge and covers arbitrary generated counts. The following exact seven-machine totals use the $u=i+1$ convention.

### Standard Frodo-640

The [concrete formula](BitShortRowsConcrete.lean) gives $k=76{,}928$ and $f=128$. The compact packet printer uses 77,204 states. The separate [single-key printer](BitShortPrint.lean) accepts a bare public key and uses 275 states.

| Digest batch | 1 user | 32 users |
| --- | ---: | ---: |
| Fixed-width output bits | 7,586,818,866 | 7,488,977,762,868 |
| Compact output bits | 77,200 | 2,461,968 |
| Compact printer steps | 77,205 | 2,462,035 |
| Printer and all six unary generators, steps at $w=0$ | 232,166 | 7,403,396 |
| Digest wires | 128 | 4,096 |
| Private calls per pass | 2 | 64 |

The six unary generators print the width, printing clock, bit count, gate count, boot count and complete script count. Together with the printer they have $386559+w$ states. With $a$ supplied packet bits, their total time bound is $231330i+232166+w$ and their summed space bound is $1850661i+2243957+9w+3a$ bits.

[BitShortRowsBudget](BitShortRowsBudget.lean) charges $2u(2j+1)$ private calls for $j$ amplification iterations and includes the $m^3+1$ static field charge in both time and space. `coins_exact` identifies the mean over finite seeds with the mean over the ideal private table using the maximum iteration index for the mode. [BitShortRowsPhysical](BitShortRowsPhysical.lean) gives exact primitive costs and an explicit ceiling. For one standard Frodo-640 user, one pass and zero extra work bits, this ceiling alone is 46,037,212,666,207,712 gates. It is an upper bound in the private evaluator model, not a measured runtime.

The compact subsystem charges incoming bits consumed by decoding. Its totals assume a supplied serialized packet and exclude packet preparation, internal IETF conversion and construction of typed intermediate lists. Its description savings do not establish a comparable speedup for the adaptive computation.

## Reproduce

Run these commands from the repository root.

```sh
python3 -B Lean/MultiTarget/resources/digest_cost.py --profile 640 --users 32
python3 -B Lean/MultiTarget/resources/test_count.py
sh Lean/MultiTarget/check.sh --resources
```

The [calculator](digest_cost.py) evaluates the closed formulas with integers. It supports all three standard profiles. The optional `--cache` switch includes matrix bits already present in the input. Use `--iterations` to change $j$. The calculator reports upper bounds for primitive work and the combined digest layer separately from exact description lengths.
