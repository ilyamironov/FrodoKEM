# A finite circuit for the public quantum CPA test

This is a paper bound. Lean supplies the register sizes and the state identity used below. The circuit synthesis and its cost estimates here are separate arguments.

Fix a source strategy, the parameters and one mode of [`publicJointCPA`](../lean/PublicJoint.lean). Assume a finite public setup space and the standard salted widths. We give one nonuniform circuit for **all** public inputs and both values of the hidden bit. An elementary gate is an arbitrary exact one-qubit unitary, CNOT or Toffoli. Wires start at zero. Count each bit transferred, single-bit measurement and classical left-or-right call as one additional operation. The challenger pays for generating the setup, keys and encryptions. We charge the circuit for receiving all their public outputs.

## Classical wires and randomness

Write $b(A)=\lceil\log_2 |A|\rceil$ for each nonempty finite alphabet. Use separate fixed injective encodings. Let $X$ be the public setup alphabet, $T$ the space of entire expansion tables, $P$ the public key type and $C$ the ciphertext body type. With $u$ users, $c$ slots per user and $N=uc$, reserve

$$
B=b(X)+b(T)+u b(P)+N b(C)
$$

bits. This includes the full shared table and one copy of each key. Repeated slot references use the same wires.

Let $D,M,S,R$ be the digest, message, salt and encryption seed types. Take $|D|=|M|=2^\ell$, $|S|=2^{2\ell}$ with $\ell\ge1$. The private tape uses

$$
r=\ell\big(u+6N+|P|+|D||M||S|+|C||S||M|\big)
$$

independent bits by [`Storage.tapes_bits`](Storage.lean). Prepare them with Hadamards and measure in place. [`resample`](../lean/SignedView.lean) takes $u$ fallback words and a full digest function. [`Signed.adversary`](../lean/SignedCPA.lean) takes two message vectors, salts and `Exchange.Coins`. The latter supplies two full functions and two further message vectors. [Storage.tapes_uniform](Storage.lean) proves that the uniform bitstring has the required product law under a suitable bijection. Use a fixed concatenation of the fields in draw order and enumerate function inputs in a fixed order. All widths are exact, so the two message vectors occupy known wires. Sampling independent tapes early preserves their joint law.

Send the two proposed messages at each of the $N$ statically indexed ports once. Retain the second vector for the test. The challenger uses one common bit and fresh independent encryption seeds. Receive the bodies into the reserved wires. No further calls occur during amplification.

For one pass set $L=1$. Otherwise use the prescribed $L\ge1$. Draw $i$ uniformly in $[0,L)$ on $j=\lceil\log_2 L\rceil$ wires. For $j>0$ apply a unitary with first column $L^{-1/2}\sum_{i<L}|i\rangle$ and measure. Reflection in the hyperplane perpendicular to the difference between the zero basis vector and this column works. For $j=0$ take $i=0$ directly. The total number of classical control wires is $w=B+r+j$.

## Reproducing the readout

Set $t=Q+d$ for the transform and decapsulation budgets. Let $Z$ be `Parallel.Work` including the source lanes, and $h$ the maximum `Transport.height` of the emitted code in [`tester`](../lean/WireLocal.lean) over the finite classical inputs. With $a=|D||M||S|$, [`Storage.dense_register_card`](Storage.lean) bounds the [controller](../lean/PublicTest.lean) register dimension by

$$
\Delta=(2t+2)|M||Z|(|R|+1)^a (|Z|+a+1+|M|)^h .
$$

This counts the flag positions, the full optional-seed database and the deferred records. Use $k=\lceil\log_2\Delta\rceil+1$ qubits including an output bit. Embed each branch's basis in these wires, extending operators by the identity on unused labels.

For every valid control word, use the plan of [`publicCPABranch`](../lean/PublicSigned.lean) at those data. In particular [`publicTest`](../lean/PublicCCA.lean) chooses the source strategy at the given public setup and table. First permute the zero label to `(none, plan.initial)`. Run the monitor once, then repeat the hit reflection, inverse monitor, input reflection and monitor $i$ times. Finally XOR membership in `Flag.hits` into the output bit. The input reflection negates every label except `(none, plan.initial)`. [matrix_count](Counts.lean) bounds this sequence by $4i+3\le4L-1$ matrices. The monitor includes state preparation, source operations and the reduction's local encryption and table computations. [`execute_trace`](../../FrodoSecurity/SecurityProofs/Quantum/RewindWork.lean) identifies the state before the XOR with the state measured by [`Public.readout`](../../FrodoSecurity/SecurityProofs/Quantum/RewindIND.lean).

Run every word's sequence controlled on equality to that word. Pad invalid words and shorter sequences with identities. Exactly one sequence acts. Measuring the output therefore gives the required conditional law. Averaging over the tapes, returned bodies and public inputs gives the same two branch probabilities and hence the same absolute signed difference. The advice below contains every sequence in advance, independent of the actual input, private draws, hidden bit, secret keys and challenger coins.

## Elementary gates

A unitary on $n\ge1$ wires controlled on $s$ further wires costs at most

$$
G(s,n)=4^n(2n-1)\big(4(s+n)+6\big)
$$

gates and $s+n$ clean scratch wires. Put $G(0,0)=0$ for the omitted sampler.

1. For $p=2^n$, eliminate subdiagonal entries column by column with at most $p(p-1)/2$ two-row rotations. On a pivot pair $(x,y)$ use rows $(\bar x,\bar y)$ and $(-y,x)$ divided by $\sqrt{|x|^2+|y|^2}$, skipping zero pairs. Earlier columns remain zero on these rows. The remaining triangular unitary is diagonal by column orthogonality. Implement its phases with at most $p$ two-level gates, then undo the rotations in reverse order. This takes at most $p^2$ two-level gates.
2. Join the two labels by flipping their differing bits one at a time. Swap along all edges except the last, act on the last pair, then undo the swaps. Each of at most $2n-1$ adjacent actions is a one-qubit gate with $s+n-1$ specified controls. Conjugate negative controls by X. Compute and uncompute their conjunction by a Toffoli chain. Together these steps cost at most $4(s+n)$ gates. Zero or one control needs no chain.
3. A singly controlled $U$ needs at most six gates. Write $U=e^{i\alpha}R_z(\beta)R_y(\gamma)R_z(\delta)$ using the usual half-angle rotations. Remove a square root of the determinant. The resulting special unitary has first column $(x,y)$ and second $(-\bar y,\bar x)$. Take cosine and sine of $\gamma/2$ equal to $|x|,|y|$, and set $-(\beta+\delta)/2$ and $(\beta-\delta)/2$ to their respective phases, choosing any phase for zero. Put $A=R_z(\beta)R_y(\gamma/2)$, $B'=R_y(-\gamma/2)R_z(-(\beta+\delta)/2)$ and $C'=R_z((\delta-\beta)/2)$. Then $AB'C'=I$ and $AXB'XC'=e^{-i\alpha}U$. Use two CNOTs for the X factors and a phase $\mathrm{diag}(1,e^{i\alpha})$ on the control. Each of $A,B',C'$ is one allowed gate.

## Totals and advice

An upper bound for online operations and for live bit or qubit wires, respectively, is

$$
\begin{aligned}
Y &= 2^w(4L-1)G(w,k)+G(0,j)+B+2\ell N+N+2r+j+1,\\
W &= 2(w+k)+2\ell N+2.
\end{aligned}
$$

The last six terms of $Y$ cover incoming data, outgoing messages, calls, tape preparation and measurement, index measurement and output measurement. Scratch is reused. $W$ allows all request wires at once. Program storage is additional.

For clarity, take the padded matrices themselves as the nonuniform description. Let $F=2^w(4L-1)+1$ include the sampler, $m=\max(k,j)$ and $v=2^m$. Charge up to $2Fv^2$ real words of input advice and $16Y$ words of instructions, including gate entries, opcodes and wire addresses. A word holds one exact real or one index large enough to address the program and data. There is no runtime matrix lookup.

One conservative preprocessing budget from this description is

$$
H=2^{14} F v^3(w+m+2)^2
$$

word operations. Count scalar arithmetic, comparisons, square root, angle and trigonometric functions, index operations, loads and stores at unit cost. For each matrix allow $v^2$ rotations or phases. Each takes at most $256v$ operations to compute its coefficients and update two rows, using fewer than 256 scalar operations and accesses per column pair. Record the rotations and emit them in reverse. Per rotation allow $2m$ edges with $1024(w+m+2)$ operations each to scan the masks, compute the constant-size one-qubit factors and emit the controlled gates. These allowances fit in $H$, including copying the advice and emitting the input, tape and measurement instructions. Even retaining every intermediate word gives peak storage at most $2Fv^2+16Y+H$ words plus $W$ wires. Charging synthesis once gives $H+Y$ operations.

The full tables, dense register and enumeration of control words make this bound enormous. The exact matrices are supplied as advice. A finite number of exact reals can require unbounded bit precision. This argument gives neither a uniform procedure for obtaining them from arbitrary Lean strategies nor an efficient implementation over a fixed finite gate set.
