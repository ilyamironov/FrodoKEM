# Preparing the monitor

[Control.compile](../lean/ControlCompile.lean) chooses a unitary by
orthonormal extension. Its proof establishes existence without providing
a cost for implementing it or its inverse. The packed monitor instead
starts at a basis label and executes a supplied source circuit followed
by the operations preceding the first probe.

## What Lean checks

1. [PrepLift.lean](PrepLift.lean) lifts a circuit through an idle register.
   A lookup routes the extra wires to the untouched part of the oracle
   interface. Shared lookups, private reads and local operations retain
   their counts, including under inversion.
2. [PrepState.lean](PrepState.lean) runs the source circuit on the work
   register. The database, reply and deferred observations retain their
   initial basis values. The source circuit can query the shared table.
3. [PrepController.lean](PrepController.lean) identifies the input of the
   reference controller by evaluating its preparation on the specified
   basis state. The replacement gives the same win probability for one
   pass and for amplification, even if the unitaries differ elsewhere.
4. [PrepPacked.lean](PrepPacked.lean) proves that every bit of the empty
   bank is zero. The theorem `packed_controller` identifies the state
   prepared on the packed wires with the encoding of the controller input.
   The packing map only occurs in the proof.
5. [PrepScript.lean](PrepScript.lean) constructs the monitor script.
   `packed_compatible` discharges the initial-state part of
   [Compatible](MonitorMatch.lean). It requires the source circuit to
   prepare the specified state and the prefix program to implement
   `first` on the encodable subspace. Each subsequent probe and the
   final decision have their own local correctness obligations.

## Charges

Let `B` bound occupied cells, `a` and `b` be address and seed widths,
and `n` be the history depth. The theorem `wires_bits` bounds the register
size before the hit flag by

```
bits M + bits Z + (B+2)*(a+b+2) + n*bits (Y ⊕ M)
```

Here `M` labels a reply, `Z` the source workspace and `Y` an observation.
The initial label specifies the source basis state, the empty bank and
the same blank reply and history labels used by the reference compiler.
[MonitorWork.lean](MonitorWork.lean) charges the hit flag separately.

The theorem `script_cost` charges the source and prefix once per pass,
then both sweeps and the flag and phase operations. In
`script_small`, the bound on the source and prefix applies to their
**sum**. The theorem `script_bound` combines these counts with the register
size above. `wires_preservation` derives polynomial space for those
registers from polynomial component widths, cell count and depth. Applying
[script_preservation](MonitorPoly.lean) still requires polynomial
primitive costs, including implementation of the prefix, local controls,
input preparation and scratch. The proofs do not synthesize a circuit for
an arbitrary normalized source state.
