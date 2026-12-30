# Sparse storage for the quantum seed oracle

A basis label of the reference database assigns an optional seed to every
(digest, message, salt) address. Its dense dimension appears in
[`Storage.dense_register_card`](Storage.lean). The one-pass monitor only
reaches labels with **at most `2*(Q+d)` occupied addresses**, where `Q`
bounds the paired transform queries and `d` bounds decapsulation attempts.
This bound counts the return pass too.

## Which states fit

[`controller_prefix` and `controller_output`](SparseController.lean) apply
to `Transport.controller` with its `Paired` and `Bounded` hypotheses. They
keep the flag, work state, response and deferred observations. Amplitudes
vanish on every label above the bound. The prefix theorem covers every
split of the actual visit list, including reverse visits.

* [SparseCompiler.lean](SparseCompiler.lean) follows branch lowering,
  deferred records and compilation. Each probe's preparation preserves
  the bound and its reference operation can add one cell in either
  direction. A controlled choice takes the maximum over branches.
* [SparseMonitor.lean](SparseMonitor.lean) counts forward and reverse
  visits. The decision phase and flag updates add no cells. The proof
  starts with the state prepared from the designated input. It uses no
  sparsity assumption on an arbitrary extension of state preparation.
* [SparseRead.lean](SparseRead.lean) identifies a sorted sparse read with
  `Frame.gRead`. The reversed answer permutation gives its adjoint.
  [SparseTrace.lean](SparseTrace.lean) gives equality of the unnormalized
  branch states under the encoding and of their squared norms at every
  prefix. `fused` specializes this to the seed read followed by the final
  oracle operation. `select_eq` identifies the scan with `Transport.select`,
  including the order used to break ties.

## Slot implementation

Write `q` for a capacity bound, `m = q+2`, `a` for the address width and
`b` for the seed width. One spare slot covers a new cell and the second
covers inverse routing at a boundary output. A slot has an occupancy bit,
an address, a seed presence bit and a payload. [`layout`](SparseCost.lean)
proves injectivity on lists of length at most `m` and the exact bank size
`m*(a+b+2)`. The address encoding must preserve the order used by extraction.
For the profile order, [`profileAddress`](../../FrodoSecurity/SecurityProofs/Quantum/SparseSlotCost.lean)
uses `a = 8*(2*secBytes + saltBytes)`, and `seedBits` uses
`b = 8*seedSEBytes`. Another order needs its own ordered encoding and price.

[`support_embedding` and `packed_card`](SparseWidth.lean) lift the bank
encoding to the support of a complete monitor state. Given the invariant
from `controller_prefix`, use `q = 2*(Q+d)`. For a flag alphabet of size
`F`, response and workspace sizes `M` and `Z`, and `h` records each with
`Y` possible values, the encoded register has
`F*M*Z*2^(m*(a+b+2))*Y^h` labels. This counts allocated positions,
including unused encodings. The temporary routing bank is separate.

[`query_exact`](SparseCircuit.lean) pulls the output index through reversible
routing, decompresses the selected cell, applies the answer permutation,
recompresses and undoes routing. It proves the amplitude equation at every
reachable output given agreement on canonical input labels, including zero
amplitudes. This equation permits entanglement with the caller. Unused
positions and temporary wires start clean. It places no requirements on
the extension to invalid labels.

[`extraction_exact`](SparseExtract.lean) computes the first matching address
into an arbitrary destination by XOR. It visits all padded slots, keeps two
temporary bits per slot and clears them on the return pass. The destination
includes a presence flag for no match. `sweep_twice` proves cancellation.
For the controller, the row predicate compares digest and salt and checks
the body by re-encryption. Although `count_tests` allows early stopping
on a classical label, the coherent charge uses the full padded scan.

## Charges

Let `A` price reversible address generation, `W` the controlled answer,
`T` one reversible row predicate including the presence tests and
re-encryption, and `S` the required caller scratch. Each price covers
either direction. Write `B = routeBudget m a b` for the proven bound on
the split and merge circuits. The model counts a Boolean target toggle
controlled by at most three wires as one gate, and uses the controlled
Hadamard and zero-test circuits of
[SparseHadamardGates.lean](../../FrodoSecurity/SecurityProofs/Quantum/SparseHadamardGates.lean).

| Operation | Upper bound |
| --- | --- |
| Seed read or its adjoint | `2*A + 2*B + 2*(8*b+1) + W` |
| Coherent extraction or its inverse | `m*(2*T+a+3)` |
| Reusable workspace in bits or qubits | `2*m*(a+b+2) + b+1 + b + a + B + 2*m + a+1 + S` |

[`readCharge_le` and `space_le`](SparseCost.lean) account for both banks,
the routed payload, the ladder, the address, Boolean scratch, the scan
flags and its output. [`Simulation.sparse_bound`](Preservation.lean) proves
polynomial closure for these prices. Charge each scheduled read and scan,
including calls made during uncomputation.

These bounds concern the seed database. The calling circuit still pays for
the other oracle interfaces, input and history registers, control logic,
state preparation and local gates. A bound on occupied cells alone says
nothing about the cost of selecting among branches. The [compiled monitor](MonitorGame.lean) uses the controller's prefix bound to justify its reverse sweep. [Source preparation](Prep.md) and [history-controlled programs](Dispatch.md) have separate cost bounds. [`compiledCCA`](MonitorCost.lean) accounts for the resulting monitor and its inverse in both readout modes under the [component assumptions](Polynomial.md).

## Frodo body comparison

The [arithmetic implementation](Adaptive.md#coherent-equality-and-first-match) computes encryption from live operands and the supplied expansion row. It includes the first matching key on digest collisions. The formulas below describe the earlier literal implementation only.

For the [uniform gate set](Uniform.md), [`RowCheck.first`](UniformExtract.lean) specializes the extraction rule above. Supply the target digest, body, salt and a key whose encryption agrees with the reference encryption at that digest. The implementation runs the same comparison on every slot, including padding. It XORs the selected address into an arbitrary destination and restores the two temporary bits per slot.

Let $h$ be the width of the [comparison input](UniformRow.lean), $r$ the length of its literal list, and $d=2+8(\mathrm{secBytes}+\mathrm{saltBytes})$ the width of the two flags, digest and salt together. The substitution for the row price is

$$
T=2+2\bigl(1+r(6h+3)\bigr)+(8d+1).
$$

The first two operations fetch and erase a shared expansion response. The body test runs twice to clear its output. Comparing two live tag registers uses two XOR passes and an equality ladder. Each slot runs the complete row comparison twice, once to compute the hit and once to erase it. Thus the scan makes four shared expansion calls per slot.

The literal list can be as large as the product of the numbers of seeds, public keys, messages and possible encryption buffers. It is fixed for a given profile and fixed public primitives, independent of the shared table. The price excludes forming the request, resolving the representative key on a digest collision, and converting a caller's encoding to the stated input wires. The generic read operation still needs its address and answer circuits.
