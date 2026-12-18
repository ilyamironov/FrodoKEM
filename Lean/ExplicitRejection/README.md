# Explicit versus implicit rejection in the Fujisaki–Okamoto transform

[Main theorem](FO/Polytime.lean) · [Polynomial time](FO/Prices.lean) · [Proof guide](PROOF_GUIDE.md) · [Run the checks](#verification)

**For the single-challenge $\mathsf{FO}_m$ transform, security with implicit rejection implies security with explicit rejection** when the loss below is negligible and the simulator's operations are efficient. The proof uses the quantum random-oracle model (QROM) and permits quantum decapsulation queries and adaptive measurements after the challenge.

An invalid ciphertext produces a failure signal under explicit rejection and a fallback key under implicit rejection. The rejection rule only affects decapsulation. A passive adversary sees the same challenge in either game, so an implicit-rejection CCA adversary can run it using zero decapsulation queries.

## What Lean proves

[`FO.Poly.polynomial_security`](FO/Polytime.lean) constructs a passive KEM adversary $B$ from an explicit-rejection adversary $A$. It proves the advantage and resource bounds for **the same $B$**.

$$
\operatorname{Adv}^{\mathrm{CCA}}_{\mathrm{exp}}(A)
\le
\operatorname{Adv}^{\mathrm{CPA}}_{\mathrm{passive}}(B)
+ 16q_G^2\delta + 2\sqrt{2}\,q_Ds .
$$

Advantage is $\lvert\Pr[\hat b=b]-1/2\rvert$. The passive term measures the advantage in distinguishing the KEM challenge key from a uniform key. The comparison allows different running times and query budgets.

| Oracle | Maximum calls by $A$ per path | Maximum external calls by $B$ per path |
| --- | ---: | ---: |
| Encryption coins $G$ | $q_G$ | $2q_G$ |
| Key derivation $H$ | $q_H$ | $q_H+q_D$ |
| Decapsulation | $q_D$ | $0$ |

### Game and assumptions

A uniform seed $i$ determines a public key and a decryption function $D_i$. Write $E_i$ for public encryption under that key. The scheme is fixed before sampling independent uniform random functions $G$ and $H$ on the finite, nonempty, ordered message space. Their outputs have $\ell$ and $n$ bits, respectively.

1. The challenger samples a uniform message $m^\star$ and a fair bit $b$. It gives $A$ the public key, $c^\star=E_i(m^\star;G(m^\star))$, and either $H(m^\star)$ for $b=1$ or an independent uniform key for $b=0$.
2. The adversary may make superposition queries. Decapsulation accepts $c\ne c^\star$ exactly when $D_i(c)=x$ for a message $x$ and $E_i(x;G(x))=c$. On success it XORs $H(x)$ into the key register and flips a validity bit. Rejection leaves both registers unchanged. The challenge ciphertext always gets the rejection encoding.
3. The adversary guesses $b$. Its circuit can depend on the public input and branch on intermediate projective measurements.

[`FO.Parameters`](FO/Security.lean) requires nonnegative per-seed bounds $e_i,p_i$. For uniform encryption coins $r$,

$$
\begin{aligned}
\Pr_r[D_i(E_i(x;r))\ne x] &\le e_i &&\text{for every }x,\\
\Pr_r[E_i(x;r)=c] &\le p_i &&\text{for every }x,c,\\
\mathbb{E}_i[e_i] &\le \delta, &&\mathbb{E}_i[p_i]\le s^2,\quad s\ge 0.
\end{aligned}
$$

The bounds hold uniformly over messages **before** averaging over seeds. An error estimate averaged over random messages alone is insufficient. A mean peak probability of at most $2^{-\gamma}$ permits $s=2^{-\gamma/2}$.

### Simulator and running time

The simulator stores a compressed oracle on two tapes of $Q=q_G+2$ slots each. The public test $E_i(x;G(x))=c^\star$ selects the external coin oracle on a match and the private oracle otherwise. To simulate decapsulation, it scans the occupied entries in message order and hashes the first match. A miss or challenge query uses a public dummy address and returns the rejection encoding.

[`trial_eq`](FO/Polytime.lean) proves that the machine and the sorted logical simulator have identical winning probabilities for each fixed draw of the game randomness. The loss comes from replacing genuine decapsulation and the original oracle interaction with that simulation.

Let $T$ bound the number of source steps on each path, including measurements. [`execution_time`](FO/Time.lean) bounds the cost in reversible word-circuit units by

$$
N=2+n+3T+q_G(1248Q^2+352Q+50+8\ell)+q_D(108Q+48).
$$

[`priced_bound` and `polynomial_family`](FO/Prices.lean) give a bound of $LN$ and prove polynomial growth if $\ell,n,q_G,q_D,T,L$ are polynomially bounded. The price cap $L$ must cover the supplied primitives and interfaces, including controlled encryption tests, addressing, cleanup, and the source controller. A concrete instantiation must justify those costs.

## Verification

This directory is a standalone Lake project pinned to Lean and Mathlib 4.36.0. With Elan and Git installed, run the following command from the repository root.

```sh
./Lean/ExplicitRejection/check.sh --cache
```

Omit `--cache` to skip the optional Mathlib cache download. [`check.sh`](check.sh) builds [`FO`](FO.lean) with warnings treated as errors, then runs two checks.

- [`Audit.lean`](Audit.lean) prints the main statements and checks the transitive axiom dependencies of every project theorem against `propext`, `Classical.choice`, and `Quot.sound`.
- In the full checkout, [the shared checks](../Tests/claims/explicit.txt) audit the named reductions (`FO.security`, `FO.Adaptive.security`, `FO.main_bound` and `FO.Poly.polynomial_security`) and inspect transitive axiom dependencies before replay. A standalone copy without the sibling audit directory retains its own checks.
- [`Replay.lean`](Replay.lean) replays the safe, total declarations in a fresh kernel environment containing only the external imports. It rejects project axioms, direct uses of `sorryAx`, and missing key theorems. It skips compiler-generated unsafe or partial helpers and checks every theorem.

## Relation to the papers

The public challenge test follows Ge, Shan and Xue ([CRYPTO 2023](https://doi.org/10.1007/978-3-031-38554-4_10)). In [ePrint 2023/862](https://eprint.iacr.org/2023/862.pdf), see Theorem 2, Figure 4, game $G_6$, line 11, and Theorem 6 for the security implication. The paper uses $H$ for coins and $G$ for keys. The Lean development reverses those names.

This is an independent proof of the implication studied by Hövelmanns and Kudinov in [ePrint 2025/062](https://eprint.iacr.org/2025/062.pdf). The bound above belongs to this development. The printed proofs and constants in the two papers remain outside the verification.

The theorem excludes prechallenge interaction, multiple challenges, and concrete KEM implementations. [`Reverse.lean`](FO/Reverse.lean) proves the converse at the level of answers and one coherent query with a separate fallback domain. A full adaptive converse remains outside the result.
