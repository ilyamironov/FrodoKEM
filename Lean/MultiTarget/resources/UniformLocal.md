# Elementary gates and coherent port access

[`Local.run`](UniformLocal.lean) acts on one port header and a bank of work bits. The work alphabet consists of X, CNOT, Toffoli, Hadamard, T and its adjoint. A CNOT or Toffoli with repeated indices acts as the identity. A work bit can also record equality with a specified header value, or control a transposition of two header values.

Let $a$ be the width of an injective binary encoding of the header. The following [gate counts](UniformLocalCost.lean) use clean scratch reusable between calls.

| Operation | Gates | Scratch bits |
| --- | ---: | ---: |
| Work gate | 1 | 0 |
| XOR an equality test into a work bit | $6a+3$ | $a+1$ |
| Controlled header transposition | $25a+4$ | $a+1$ |

The ladder tests one literal at a time. Each stage applies a Toffoli with up to two X gates for a negative control. It clears the intermediate conjunction after the recursive call. Including the final CNOT gives $6a+1$ gates. The equality instruction uses two further X gates for its constant enable bit.

To swap header values $u,v$, compute the exclusive OR of the two controlled equality tests in one extra bit. When that bit is set, flip every header wire on which the encodings of $u$ and $v$ differ. Membership is unchanged, so two reversed tests erase the bit. The count includes four ladders and up to $a$ CNOTs. If $u=v$, both tests agree and the transposition is the identity.

`PortGate.read_clean` and `PortGate.swap_clean` prove the basis actions and restoration of scratch. `read_gate` and `swap_gate` give the amplitude equalities at encoded labels. These prices cover access to the header wires only. The oracle call itself is accounted for separately.

## Reverse passes and complete instruction cost

[`Local.run_dagger`](UniformLocalInverse.lean) proves the adjoint rule for every elementary gate. [`dagger_run` and `dagger_cost`](UniformAdjoint.lean) prove the corresponding result for a parsed block. The compiler reverses the list, interchanges T with its adjoint, and leaves both XOR instructions unchanged. These identities hold for every fixed expansion table and private tape.

[`physical`](UniformTariff.lean) follows the parsed token stream, charges each elementary work gate and shared call, and counts both Horner sweeps for each private hash. Each probe computes and clears its predicate on the forward and reverse visits. The count also includes the first-hit writes, decision phase and an allowance of one gate for each terminal identity. At iteration $j$ there are $2j+1$ passes and $j$ pairs of reflections. The upper bound `physical_le` is expressed in terms of the executed circuit on the chosen coefficient seed.
