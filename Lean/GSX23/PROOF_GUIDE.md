# Proof guide

[Statement and assumptions](README.md) · [Main theorem](FO/Polytime.lean) · [Cost model](FO/Prices.lean)

Start with [`FO.Poly.polynomial_security`](FO/Polytime.lean). Read the proof in two parts.

1. [`fast_security`](FO/SortedSecurity.lean) bounds the gap between the explicit game and a logical simulation with a sorted database.
2. [`trial_eq`](FO/Polytime.lean) proves that the finite-tape implementation realizes the logical simulation exactly for every choice of seed, message, oracle tables, challenge bit, and independent key. The same compiled program appears in [`query_counts`](FO/Polytime.lean) and [`execution_time`](FO/Time.lean).

The simulator takes the public key, ciphertext, presented key, public algorithms, and a fixed public dummy message. Its inputs exclude the secret key, challenge message, and hidden bit.

## The security loss

[The game](FO/Adaptive.lean) uses full uniform random functions. The private database enters through a change of representation in the proof. [`tree_compare_sorted`](FO/SortedSecurity.lean) compares fixed trials in three steps.

| Step | Bound for seed $i$ | Lean argument |
| --- | --- | --- |
| Replace the genuine decapsulation action with a check on the compressed database that still uses the secret key. | $2q_D\sqrt{2p_i}$ | [`dOp_bound_scaled`](FO/Dec.lean) and [`tree_hybrid`](FO/TreeHybrid.lean) |
| Replace the secret-key check with the first matching entry in message order. | $(2q_G^2-q_G)\,8e_i$ | [`secret_eq_fast`](FO/SortedSecurity.lean) and [`tree_sector`](FO/TreeSector.lean) |
| Replace the hidden-message test with the public comparison $E_i(x;G(x))=c^\star$. | At most the collision indicator for $q_G>0$, zero otherwise | [`tree_test`](FO/TreeCompare.lean) and [`collision_bound`](FO/Average.lean) |

A collision here means that a second message encrypts to the challenge ciphertext under the sampled coin function. For a fixed function, at most one message in each colliding group can decrypt correctly. Each group of size at least two therefore has at least half its messages decrypt incorrectly. Averaging over a uniform message and the coin function bounds this event by $2e_i$.

## Why the correctness term stays quadratic

The private database is in the bad sector if it contains an entry that
decrypts incorrectly or if the hidden message's cell is nonblank. Under
the ideal predicate that cell stays blank. Including it in the bad
projector makes agreement on every good basis state immediate. Both
decapsulation checks preserve the two sectors.

Only a coin query moves amplitude between the sectors, at cost
$b=2\sqrt{2e_i}$ in operator norm. At a node let $M$ denote mean squared norm
of the two branch vectors, $P$ their mean bad weight and $d$ the distance
between their good components. For $j$ remaining coin queries the
adaptive proof bounds the difference of centered winning probabilities by

$$
d\sqrt{M}+P+4jb\sqrt{MP}+(2j^2-j)b^2 M.
$$

This expression dominates the sum of the two child estimates by
Cauchy–Schwarz, even when a branch has different probabilities in the
two experiments. At the root $M=1$ and $P=d=0$. The public challenge test
adds at most $2e_i$ on average if $q_G\ge1$. It costs zero if $q_G=0$.
Thus for positive $q_G$ the coefficient is
$16q_G^2-8q_G+2\le16q_G^2$. The separate decapsulation replacement contributes
$2q_D\sqrt{2p_i}$. By Cauchy–Schwarz, $\mathbb E_i[\sqrt{p_i}]\le \sqrt{\mathbb E_i[p_i]}\le s$.
[`finish`](FO/Finish.lean) combines the averages.

## From the logical simulator to the machine

1. **Sorted database.** [Sorted](FO/Sorted.lean) orders the occupied
   addresses. [SortedSecurity](FO/SortedSecurity.lean) proves the security
   comparison with the first matching entry in this order. On good
   databases any match gives the unique decrypted message. On other
   databases the proof retains the bad-sector bound. It never assumes
   that different tie-breaking rules agree everywhere.
2. **Fixed layout.** [Bridge](FO/Bridge.lean) proves equality at every
   measurement and final event between this logical simulation and one
   using two tapes of $Q$ slots each. One spare slot covers the intermediate
   reflection and the other is used in the proof of the exchange on
   neighboring labels. [Exchange](FO/Exchange.lean) uses the second tape
   to compute, swap and clean the addressed cell. The operation is a
   permutation even on inputs that do not encode a database.
3. **Reversible scans.** [Stream](FO/Stream.lean) computes suffixes with
   only neighboring slots as inputs. [Word](FO/Word.lean) expresses each
   output as a fixed multiplexer circuit. [WordRev](FO/WordRev.lean)
   computes it, writes one target, then reverses the computation.
   [Update](FO/Update.lean) checks that these blocks implement the scans,
   including their inverse passes. Each block uses at most 63 word gates.
   An exchange uses two such scans and $Q+1$ swaps. Its added cost is
   $312Q^2+79Q+7$. A read adds $18Q+3$ and a route adds $18Q+7$.
   [Reversible](FO/Reversible.lean) stores one buffer per suffix and restores
   it. The largest history has $Q+1$ buffers, each containing two $Q$-slot
   arrays and one coin field.
4. **Quantum operations.** [Hadamard](FO/Hadamard.lean) implements the
   tagged-cell reflection in $4\ell+1$ gates with $\ell$ clean work bits.
   Each gate touches at most three wires before adding an outside control.
   [Prepare](FO/Prepare.lean) handles the uniform register.
   [Machine](FO/Machine.lean) uses a test bit, a route word and a coin word.
   [Hardware](FO/Hardware.lean) runs the expanded word code.
   [PulseIso](FO/PulseIso.lean) proves each instruction preserves the norm
   on the entire space, including labels with nonblank scratch.
5. **External queries.** [MachineProof](FO/MachineProof.lean) proves
   exact amplitude equality and cleanup. Each $G$ query loads the external
   reply, performs two cell reflections around a controlled read, and clears
   the reply. For each decapsulation, the router computes and erases the
   matching address in each of three phases. The middle phase performs one
   ordinary hash XOR even on a miss. [BankXor](FO/BankXor.lean) proves
   the response and cleanup identities. [trial_eq](FO/Polytime.lean)
   gives equality of the physical and sorted logical trials **before**
   averaging over the challenge.
6. **Adaptive execution.** [Online](FO/Online.lean) translates a single
   controller response to at most 17 instructions and retains the same next
   state for either outcome. Its bounded unfolding equals the compiled
   tree. Thus the controller can follow the measured path without building
   the unvisited branches. The source supplies its next response.

## What the running time counts

Let $T$ be the maximum source depth and $Q=q_G+2$ the number of slots on each tape. [`online_emit_length`](FO/Online.lean) counts the emitted instructions. [`emitted_cost`](FO/Time.lean) counts their expanded cost. For example, the 17 instructions for a coin query include four tape exchanges, which account for the quadratic dependence on $Q$.

The bound in the [README](README.md) adds two units for source preparation and the final test. A clean
hash register takes $n$ Hadamards to prepare. Sequential costs add. At a measurement the bound charges one unit plus the cost of the more expensive branch. The time bound allows three units per source step before adding the extra costs of coin and decapsulation queries.

| Source instruction | Machine instructions | Charged units | Ordinary queries |
| --- | ---: | ---: | --- |
| Local gate | 1 | 1 | 0 |
| Measurement | 1 measurement | 1 | 0 |
| Coin query | 17 | $1248Q^2+352Q+53+8\ell$ | 2 to $G$ |
| Hash query | 3 | 3 | 1 to $H$ |
| Decapsulation | 9 | $108Q+51$ | 1 to $H$ |

The machine counts one interface operation per instruction and adds the
length of its reversible subcircuit. [gates_exchange, gates_read, gates_route
and gates_cell](FO/Hardware.lean) identify these costs with the circuit
lengths for **every** control value. A word stores an optional message,
coin string, or pair. Word operations include a transposition of the blank
value with a controlled value, a controlled selection, and writing a test
bit. The tests include equality, message order and the public predicate
$E_{pk}(x,r)=c$. Their clean reversible implementations are supplied
primitives. The cell circuit has its own bounded-arity decomposition.

[Prices](FO/Prices.lean) allows distinct charges for preparation,
measurement, the final test and each interface operation, plus a common
upper price for internal primitives. If these prices are bounded by $L$,
`priced_bound` gives a time bound of $L N$. The price must cover all work
of the corresponding operation, including controls, inverses, address
computation and cleanup. In particular the interface must cover the
source controller, its initial state, local gates in the real representation
with one extra bit, measurement predicates, query addresses and output
test. The program receives a public dummy message for a miss.

The polynomial-family result uses the definition
$\exists a,k\in\mathbb N,\ \forall i,\ f(i)\le a(i+1)^k$.
It assumes polynomial bounds for $\ell,n,q_G,q_D,T,L$.
The depth bound $T$ already bounds the number of hash calls on each path. No cost is assigned to
enumerating a random function or to sorting a full table. Neither operation
occurs in the machine. The functions and sums in the probability
semantics describe a quantum experiment. Evaluating these sums classically
is outside the runtime claim.

The proof uses exact amplitudes. Implementations of the supplied operations, a uniform bit-level circuit generator, and a hardware netlist are outside its scope.

## Related results and supporting lemmas

The [adaptive query bound](FO/AdaptiveBits.lean) uses the same hybrid and sector estimates with a different lookup rule. The polynomial-time result proves the sorted lookup case separately because the two rules can disagree on bad databases. The [straight-line result](FO/Standard.lean) uses induction on lists of gates.

| Mathematical step | Lean entry points |
| --- | --- |
| Exact splitting of a uniform oracle at the challenge message | [split_avg and collision_bound](FO/Average.lean), [ideal_avg](FO/Adaptive.lean) |
| The reflection and its commutator on a coin fiber | [reflectCell_comm](FO/Cell.lean), [rot_comm](FO/Rotation.lean) |
| Purification of the random table, initially empty in the compressed basis | [pure_blank, pure_mass, pure_rot](FO/Purify.lean) |
| Exact genuine oracle and decapsulation actions | [gOp_pure and dOp_pure](FO/Exact.lean), [tree_exact_run](FO/TreeExact.lean) |
| Replacing the secret test on the decompressed cell | [dOp_bound_scaled](FO/Dec.lean), [tree_hybrid](FO/TreeHybrid.lean) |
| Removing the key and controlling database errors | [secret_eq_public and gOp_bound](FO/Good.lean), [tree_sector](FO/TreeSector.lean) |
| Combining both replacements and the public challenge test | [tree_compare](FO/TreeCompare.lean), [finish](FO/Finish.lean) |
| Implementing the two external queries to $G$ | [compileG_correct](FO/CompileG.lean) |
| Implementing one external $H$ call on each decapsulation | [compileD_correct](FO/CompileH.lean), [readW_xor](FO/Xor.lean) |
| Compiling measurements and counting path budgets | [xorTree_correct, xorTree_g, xorTree_h](FO/TreeCompile.lean) |
| Complex amplitudes and the extra real coordinate | [realify_mass](FO/Complex.lean), [tree_real_prob](FO/TreeExact.lean) |
| Inequality and budget for the adaptive query compiler | [security and compiler_budget](FO/Adaptive.lean) |
| Bit-string theorem with no extra action-law premise | [bitstring_security](FO/AdaptiveBits.lean) |

[`no_decap`](FO/NoDecap.lean) proves the exact passive identity for the real response-permutation model when the adversary makes zero decapsulation queries. For the converse, [`implicit_of_explicit` and `Reverse.simulate`](FO/Reverse.lean) show how to answer one implicit query with two explicit queries and one fallback query, with a fixed seed and a separate fallback domain.
