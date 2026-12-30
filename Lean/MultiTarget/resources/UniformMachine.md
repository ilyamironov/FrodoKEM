# Generating the circuit and drawing its coins

## Uniformity

[`Uniform`](UniformMachine.lean) requires one deterministic machine for the entire family. Its input starts with $n$ ones and a zero, followed by the public data. A transition can see only the finite control state, the current read-only input cell and one work-tape cell. It may write one work bit or blank, move each head at most one cell, and emit at most one symbol from a fixed finite alphabet. It cannot read its output. A machine must enter its halt state within the certified polynomial number of transitions.

The clock bound belongs to the proof. The machine cannot read it. Halting configurations persist, and `Machine.unique` proves that any two sufficient time bounds give the same output. This prevents a separate advice string from being hidden in the choice of stopping time. [`copy_emits`](UniformMachine.lean) gives a one-state example with exactly $n$ output symbols and a budget of $n+1$ transitions.

In $k$ transitions at most $k$ symbols are emitted. Let $i$ be the public data length in bits, $s$ the number of control states and $a$ the number of possible output symbols. At any step up to $k$, `Uniform.space_bound` reserves at most

$$
(s+1)+3(n+i+3+2k)+(1+\lceil\log_2 a\rceil)k
$$

bits. The control uses a one-hot representation including halt. Each tape cell stores a bit or blank and a head marker. Each output position includes an occupancy bit. This counts both tapes, every visited cell and all emitted symbols. The transition unit is one finite-control step, including a possible write of a fixed-alphabet symbol. In particular a profile and its alphabet stay fixed as $n$ grows.

## Input format

[`sourceInput`](UniformInput.lean) concatenates the serialized public keys in increasing user order. [`publicInput`](UniformInput.lean) then appends one fallback per user, followed by slots in user order and then challenge order. Each slot gives its salt, first pad, second pad, ciphertext body and candidate message. All fields use the [Figure 5 encoding](../../FrodoSecurity/SecurityProofs/Figure5/Wire.lean). Both encodings are injective at fixed dimensions. Theorems `sourceInput_exact` and `publicInput_exact` give exact bit lengths, and `inputSize_poly` proves polynomial size when the number of users and slots per user are polynomial.

## Sampling

Write $u$ for the user count, $c$ for the per-user cap, $b$ for the field length in bits and $s$ for the salt length in bits. [`drawTest_eq`](UniformDraw.lean) proves equality with [`sampleTest`](CoinGame.lean) at both interfaces. Before the challenge the test samples $u$ independent fallbacks and two message lists of length $uc$. After receiving the ciphertexts it samples $uc$ salts and two pads per slot. The total is $(u+4uc)b+ucs$ bits. This excludes challenger randomness.

For an amplification window $L=2^\ell$, `binaryTest_eq` implements the same test using those bits, the coefficient seed and $\ell$ independent index bits. One pass uses $\ell=0$. The coefficient seed has $2qm$ bits for at most $q$ private reads and binary field width $m$. The same seed is retained across all passes and adjoints. The proof makes no fixed-length exact sampling claim for a non-power-of-two window.

## Oracle ports

[`expand_apply`](UniformPrivate.lean) checks one tagged expansion XOR on the shared port. [`hash_checked`](UniformPrivate.lean) implements a private lookup at every amplitude. It evaluates the polynomial from the last coefficient to the first, copies the trailing $b$ coordinates into the answer by XOR, then clears the stack in reverse. `Horner.bit_clean` proves that the subcircuit for each coordinate restores its temporary bits. The measured sweeps and copy require

$$
4q(6m^3+2m^2+3m)+b
$$

gates. This counts [reversible Boolean gates](../../FrodoSecurity/SecurityProofs/Quantum/SparseReversible.lean) with at most three control inputs and a single target. The field basis and its multiplication constants are fixed by the profile. The proof bounds stack and formula scratch by the same conservative `queryWork` bound used for time.
