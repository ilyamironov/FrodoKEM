# Cost of the compiled quantum monitor

A [script](MonitorSteps.lean) supplies an initial basis label, a preparation program, $t$ probe cells and a decision program. Each cell supplies three programs for preparation, predicate evaluation and the reference operation. Let $r$ bound the number of leaves in **each** supplied program. A leaf is one fixed gate, one private read or one shared read. [`Program.leaves_eq`](MonitorWork.lean) identifies this count with the sum of shared reads and local operations after fixing any private tape. Inverses and reserving the hit register preserve the count.

[`Script.compile_cost`](MonitorWork.lean) counts the emitted program for arbitrary prices on the three kinds of leaves. Each sweep runs every cell once, computing and then uncomputing its predicate. The monitor also runs the preparation once and the decision program twice. This gives at most $D=(8t+3)r$ primitive leaves. The compiler inserts $2t+1$ flag writes, one phase and two identities. These fixed gates require no oracle calls.

| Quantity per pass | Upper bound |
|---|---:|
| Private reads | $D$ |
| Shared reads | $D$ |
| Local operations, including private reads | $D+2t+4$ |
| Register bits, given $w$ bits for the supplied register | $w+\lceil\log_2(2t+2)\rceil$ |

The extra register records the first hit or its absence. [`Script.bounded`](MonitorWork.lean) derives all four bounds from the cell count, the primitive leaf bounds and $w$. [`script_preservation`](MonitorPoly.lean) applies [finite-seed monitor accounting](OracleCost.lean) to that same code, including amplification, setup, the coefficient seed and scratch. It proves polynomial time and space when $t,r,w$, the iteration window and the nine inherited [public sizes and rates](MonitorPoly.lean) are polynomial.

The claim is relative to the [primitive cost model](Polynomial.md). In particular the local price must cover the predicate behind each flag write or phase, including its cleanup. A bound on the number of leaves alone gives no implementation cost for an arbitrary unitary. [Correctness](MonitorMatch.lean) separately requires the supplied primitives to implement the intended operations on reachable states.
