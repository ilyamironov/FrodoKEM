# Coherent adaptive dispatch on the sparse register

**What changed.** Lean now proves that the coherent monitor has exactly the public test's score for the full adaptive source language. It also bounds the emitted gates used to select instructions. The score theorem is pointwise for fixed private coefficients and a fixed shared table. The selected instruction bodies still need uniform circuit synthesis before the compact implementation can claim end-to-end polynomial time and space.

## Where to start

All names below are relative to `Frodo.Security.SeedOnly.UniformGate` unless otherwise indicated. The source files are under `Lean/MultiTarget/resources/`.

| Theorem | What it checks |
| --- | --- |
| `Coherent.direct_monitor` in CoherentAccounting.lean | Uses the direct address order. For any adaptive family, index, nonzero user and challenge counts, public data, base primitives, private coefficients, shared table and readout mode, proves equality to `Hybrid.win (publicTest …)` and bounds the selector for the same program and record height. |
| `Coherent.public_eq` and `Coherent.agrees` | Identifies the public view and auxiliary coins. The former uses matrices registered from the base primitives. The latter also identifies the structural score for arbitrary packets and any aligned encoding. |
| `Coherent.monitor_eq` | Combines boot, the ordered probe passes, the terminal phase and inverse passes. It uses the existing one-cell growth proof to justify inverse layers. |
| `Coherent.column`, `Coherent.sweep`, `Coherent.uncompute` | Proves the tick on every live column and lifts it to arbitrary supported superpositions. Uncomputation restores the input on the image of each pass. |
| `Coherent.Pins.physical` and `Coherent.Pins.reads` | Given the indicated wiring and clean temporary bits, the reversible gate list computes the selector and its inverse. The physical records give the correct source instruction on encoded inputs. |
| `Source.Adaptive.Readout.Packed.Tick.Sweep` | Provides a common allocation for the reversible selectors, proves the source and destination positions stable, and sums their actual gate charges. |

## Why it works

If two recorded histories choose different actions, a single classically chosen gate list can give the wrong output. The construction keeps the records coherent. Let $f$ be the controller's instruction word and let $B_s$ be the action decoded from $s$. Compute $f$ by XOR into zeroed bits, apply the unitary controlled on those bits, then reverse the XOR. Between clean instruction registers the resulting entry is

$$
\langle 0,y|V|0,x\rangle =
\mathbf 1[f(x)=f(y)]\,\langle y|B_{f(y)}|x\rangle .
$$

Uncomputing from the output history needs proof because instructions can write a new record. `Coherent.selected` uses the source row restriction to show that inputs choosing a different instruction cannot contribute to that output. On the matching rows, decoding recovers the exact operation. The live-support and norm argument then excludes any residual amplitude in invalid encodings or dirty instruction bits. The physical layout reserves two extra sparse slots above $4q$. The scalar proof reaches occupancy $4q+1$.

The case split in CoherentBody.lean covers every decoded action. Work gates, expansion, observation and the sparse query use the direct work-port components. Digest, selection, response, saved reply, restore and the final hash use occupancy-preserving permutations. The post-query action composes the query with the final hash. Boot and the concrete detector use the same layout with a clean instruction register.

## Selector costs

Let $q$ be the source clock, $w+1$ the work width, $u$ the user count, $c$ the challenge capacity and $n\le 2q$ the actual record height. The replay horizon is $4q$. Write $F,L,J,A,R$ for the bit widths of a frame, latch, sparse address, secret field and reply, respectively. In the code these are `Source.frameWidth`, `Source.latchWidth`, `addressWidth`, `8*p.secBytes` and `Source.replyWidth`. Set $s=w+1$ and $m=uc$. The following expressions expand CoherentPayloadBudget.lean, CoherentPayloadRoute.lean and PackedEvalCost.lean.

$$
\begin{aligned}
E &= 3+F+s+J+A,\\
Y &= 20+(4q+1)+3s+2F+u+L+(1+J)+A,\\
H &= 2(4q+2)(4q+1)^2,\\
B &= 3s+u+R+1+L,\\
O &= 2+s+u+L+1+J,\\
C &= 1+B+(2q+2)(5+J+R)+(q+1)+1+2m+O+H+Y,\\
D &= m(2L+7)+17+H\big(m(2L+2)+3s^3+22\big),\\
Z &= C(2D+1),\\
T &= 156(q+1)Z+234Y,\\
S &= (q+1)(3Z+2+C)+9Y+2 .
\end{aligned}
$$

| Quantity | Verified selector bound |
| --- | ---: |
| Instruction bits | $Y$ |
| Shared lookups | $0$ |
| Forward plus reverse at one tick, including terminal identities | $2(T+1)$ |
| One listing of boot and all probe passes | $(1+4q)\,4q\,2(T+1)$ |
| Monitor run with both visits to each probe | $(1+8q)\,4q\,2(T+1)$ |
| Allocated wires, including the history | $nE+Y+S$ |

The amplified selector bound multiplies the monitor charge by $2j+1$ for $j$ amplification rounds. For a placement on $N+1$ wires with port width $P$, either direction has a binary stream of at most $(3N+6)(T+1)(23+2P)$ bits. `Packed.Tick.serialized` proves parser recovery and charges ingestion. `Sweep.varying` allows the profile dimensions, work width, counts, record height, clock, seed bit length, field and salt widths to vary polynomially. The wiring proof uses one stable bank across ticks. It does not charge a new bank per visit.

### Frodo-640

`Sweep.monitor640` gives the following specialization for either matrix generator.

$$
\begin{aligned}
E &= 408519+w,\\
Y &= 894431+3w+u+4q,\\
C &= 1286455+7w+3u+157329q+2uc+H,\\
D &= 156039uc+17+H(156034uc+3(w+1)^3+22).
\end{aligned}
$$

For scale, substituting $q=w=u=c=1$ and $n=2$ yields an 894,439-bit instruction word, a selector allocation of 814,124,552,706,716 wires and an upper bound of 3,048,082,293,043,245,816 selector charges per monitor run. These are evaluations of conservative formulas. They give neither measured runtime nor a lower bound on any implementation.

To reproduce this example, run the following from the repository root.

```sh
python3 -B Lean/MultiTarget/resources/selector_cost.py 640 1 1 1 1
```

The positional arguments are the standard profile, users, challenge capacity, work parameter $w$ and source clock $q$. The optional `--records` sets $n$ and `--iterations` sets $j$. The calculator accepts 640, 976 and 1344. It evaluates the general formulas using integer arithmetic, with regression tests against the Lean specialization for 640.

## Controlling a shared XOR query

CoherentGuardBank.lean and CoherentGuardPrice.lean use a borrowed answer word whose initial contents may be arbitrary. The circuit performs an ordinary lookup into that word, a controlled XOR into the destination, a second lookup and a second controlled XOR. It restores the borrowed word. The unknown initial contents cancel. The control costs two ordinary queries and two banks of one Toffoli per answer bit. The proof works on amplitudes and composes through inverse circuits.

For a direct step with query bound $N$ from Wide.md, port width $P$, borrowed row width $b$, query tariff $\tau$ and controlled-local tariff $\lambda$, `Wide.Common.Direct.guarded_price` proves at most $2N$ queries and a charge at most

$$
\big(N(17P+16)+4\big)\lambda+2N(b+\tau).
$$

This standalone bound retains the controlled-local tariff. It does not synthesize arbitrary fixed unitaries or pay for all decoded bodies in the monitor.

## What remains

1. Synthesize the multiplexed action from instruction bits without enumerating all payload values. `Coherent.applyCode` supplies the exact unitary for each decoded word. `Move.physical` extends a permutation of the valid sparse image by the identity outside it. Neither construction bounds the size of a gate decomposition. In particular, reencryption inside selection must access the shared table through charged primitives.
2. Realize the same selector, body and detector on one concrete wire allocation, including the record prefix, and emit all five indexed blocks with a generator independent of hidden values. Check the costs for producing the streams as well as parsing them.
3. Derive `MatrixOracle.Corresponds` and total uniform polynomial time and space for those very streams, including primitive costs, private sampling and amplification. The existing uniform schedule in Wide.md still uses the exhaustive bank. No compact end-to-end speedup follows yet.

## Literature used

- [Gurevich and Blass, Quantum circuits with classical channels and the principle of deferred measurements](https://arxiv.org/abs/2107.08324) motivates keeping outcomes in records and deferring observation. The changing-history row proof is specific to this source language.
- [Shende, Bullock and Markov, Synthesis of Quantum Logic Circuits](https://arxiv.org/abs/quant-ph/0406176) motivates the quantum multiplexer. The direct sum gives its semantics. Polynomial synthesis needs the structure of the specific actions.
- [Amy, Roetteler and Svore, Verified compilation of space-efficient reversible circuits](https://arxiv.org/abs/1603.01635) motivates explicit restoration and reuse of temporary bits.
- [CSLib Frontier reversible circuits](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Quantum/Reversible.html) supplies the reversible Boolean construction through this project's existing Lean 4.36 adaptation in PackedBennett.lean and PackedBennettDevice.lean. No new upstream dependency was added.

## Verification

From the repository root, run `sh Lean/MultiTarget/check.sh --resources` and `python3 -B Lean/MultiTarget/resources/test_count.py`. The new modules, named axiom checks and release claims are in the resource manifests.
