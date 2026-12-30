# Compiling operations controlled by a measurement record

A bound on the largest branch leaves open the cost of selecting that
branch. For example, a different one-gate operation at every history
might require a table with exponentially many entries.

`PrivateCoins.Dispatch p Y I w` describes **one program** for a read-only
history register of width `w` and work register `I`. The history is already
stored in the specified encoding. `Dispatch.history` concatenates the
encodings of the records in `Control.Space Unit A n`. It uses exactly
`n * w` wires for `n` records of width `w`.

* A common program acts on the work register. Its oracle instructions
  use the same private tape and shared table across all histories.
* A controlled instruction reads one specified wire and applies a
  specified unitary or the identity. The compiler charges one controlled
  local operation in either case.
* Sequencing and inversion preserve this instruction structure.

`Dispatch.compile` recurses on the program. There is no loop over
histories. `Dispatch.atBits` gives the corresponding branch for a proof
of correctness. `Dispatch.compile_run` proves the direct sum equality on
arbitrary states, including coherent superpositions of histories.

## Using the history as data

To compute an address from several history bits, use the optional
`Dispatch.copyBits` on a work register with a bit bank. It XORs the
encoded record into the bank. Each wire controls one bit flip. With the
bank initially zero, a common program can read the record and compute
its address. If it preserves the bank, repeating the XOR clears it.
`copy_apply` and `copy_twice` prove the action including its inverse.
`copy_cost` counts `w + 1` local instructions per pass, including a
terminal identity, and zero oracle calls. The bank occupies `w`
additional bits.

## Proof obligations and cost

For each branch, prove correctness of the compiled gate or predicate on
the live sparse states. `Assembly.Layout.record_pack` identifies the
packing map on the joint state with packing each row separately.
`record_gate` and `record_test` transfer these proofs to the entire
history register. In particular, the test checks a common output bit.
The union of branch events describes its mathematical meaning.
`prepare_gate`, `reference_gate`, and `mark_test` specialize this result
to `Control.Line.merge`. `first_gate` and `event_test` cover the
remaining operations of `Control.Script.merge`.

`compile_calls`, `compile_queries`, and `compile_locals` are equalities.
`compile_charge` multiplies the two lowered counts by the supplied query
and local prices. `polynomial` and `copy_polynomial` give polynomial
bounds on charged work and register width for polynomially bounded
inputs. The prices must cover actual implementations of the instructions,
including controlled gates and inverses. Primitive scratch space and
any circuit description or advice must be accounted for separately.

These results require a synchronized schedule. A branch-dependent
address can be computed in the work register, but the oracle slots
remain common. An arbitrary family of individually short circuits does
not by itself supply such a schedule or a bound on its size.

## From a schedule to a monitor

`Schedule.emit` takes an initial basis label, a startup program, and a
schedule with one slot per probe. It emits an `Assembly.Script`.
`Agrees` requires that startup prepare the packed input, that the
initial gate and decision circuit realize each branch, and that each
slot implement the corresponding branch probe. The branch checks are
mathematical obligations. They add no run-time lookup.

`Schedule.compatible` proves compatibility with the public plan obtained
from `Control.Script.merge`. The initial state must be supported on
empty databases. With the growth bounds `Good` and capacity at least
twice the number of probes, `Schedule.correct` proves equality of the
single-pass success probabilities.

For `q` slots, `Schedule.Small` bounds the number of instructions in
startup plus the initial gate, the decision circuit and each primitive
of each slot by a common `n`. `compile_size` proves that lowering
preserves the count. `Schedule.bounded` gives the following bounds per
monitor pass, including both sweeps.

| Quantity | Bound |
| --- | --- |
| Private reads | `(8q + 3)n` |
| Shared reads | `(8q + 3)n` |
| Local operations after fixing the tape | `(8q + 3)n + 2q + 4` |
| Register bits | `ceil(log₂(2q + 2)) + history width + Storage.bits K` |

The work register `K` includes the optional bit bank when used. The
initial label, startup, gate descriptions and prices are inputs.
In particular, the result does not synthesize a short startup circuit
from an arbitrary vector of amplitudes.
