# The guarded `.lanePost` circuit

[LanePost.lean](LanePost.lean) is the entry point. In the namespace
`Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane`,
`certificate` proves that one binary printer halts and parses to the same
`AddressWire.Instr` list used for logical execution and seeded execution.
`parsed_correct` applies the result directly to any list returned by the parser.

The existing family interface takes a fixed Frodo profile, a uniform source,
and public size generators. At each index $j$, user count $u$ and challenge
capacity $c$ are positive. Source time $q$ and work width $w$ may be zero.
The construction uses the original $D+1$ work bits for $D=\mathtt{placeWidth}$,
including the existing selection and sparse-query reserves.

## Execution and cleanup

1. The outer guard loads the lane tag into the first clean selector wire.
   [LaneMounted.lean](LaneMounted.lean) proves the positions and contents
   of the frame, the database and the borrowed scratch bits. The address
   bus stays untouched.
2. [LanePanel.lean](LanePanel.lean) stages the frame reversibly. The
   [controlled bank](LaneBank.lean) routes the addressed row, decompresses
   the cell, performs the controlled update and undoes the routing.
   The two calls in this update compute and uncompute a private hash.
3. [LaneFiber.lean](LaneFiber.lean) and [LaneMiddle.lean](LaneMiddle.lean)
   identify the amplitudes on each fixed history and spectator slice.
   Undoing the frame conversion restores the original representation.
   The [last port](LanePanelLast.lean) uses two more private calls.
   The inverse guard clears the enable bit.
4. [LaneVerify.lean](LaneVerify.lean) proves `enabled` and `verified` for
   all logical tapes and every seeded realization. An unmatched valid
   opcode acts as the identity, including its phase. The fixed listing
   still incurs the four private calls when disabled.

At history depth $2q$, the matrix-entry proof covers input and output
occupancies through $4q+1$. For each encodable lane clock $i\le 4q$,
[LaneClean.lean](LaneClean.lean) proves the full state equality on arbitrary
superpositions supported through $4q$. The output is supported through
$4q+1$, with zero amplitude on every label outside that clean image.
The actual reversed instruction list recovers the input in both modes.
`CleanRun.column` specializes this result to individual basis inputs.

## Printer and bounds

[LaneClip.lean](LaneClip.lean) uses uniqueness of stored addresses to
justify $m=\min(4q,|\mathrm{Derive}(p)|)$. Only the first $k=m+2$
rows participate. Every omitted row is blank. [LanePrint.lean](LanePrint.lean)
selects a finite circuit template by the public counter and computes the
wire indices from the public dimensions. It enumerates neither saved histories
nor database states.

**The fixed-profile constants are large.** Frame conversion uses transpositions
indexed by the flag and source frame. The printer can contain a branch for
every clipped capacity through the address-domain size. Uniformity and
polynomial growth hold for each fixed profile. The proofs provide no
practical bound on the size of that finite control for Frodo parameters.

Write $a$ for address width, $b$ for source spill width, $P$ for port width,
$F$ for source frame width, $s$ for `Panel.size p`, $r$ for the private
field bit width and $g$ for `BitLinear.gates (p.secBytes*8)`.
The following bounds expand [LaneCost.lean](LaneCost.lean),
[LaneTariff.lean](LaneTariff.lean) and [LaneBudget.lean](LaneBudget.lean).

$$
\begin{aligned}
B &= 2\cdot 2^F(17s+15),\qquad v=a+b+2,\\
R &= 2\big[(b+1)k(2a+4)+(kv)k(2a+10)\big]+2kv+(b+1),\\
L &=4(B+2)+g+2+15(156R+69b+g+6),\\
G &= L+2,\qquad Y=G\big[3+2(3D+3)(23+2P)\big].
\end{aligned}
$$

$G$ bounds the guarded instruction count and $Y$ the binary listing in bits.
The two extra instructions load and clear the guard. With private budget
$t$, define the primitive work and setup charges by

$$
E=4t(6r^3+2r^2+3r)+r,\qquad S=2tr+r^3+1.
$$

The lane makes **four logical private calls and zero shared calls**.
The seeded circuit implements the four calls locally, so its shared-query
count is zero. $E$ bounds one reversible evaluation and $S$ includes the
coefficient bank and multiplication tensor. The same workspace is reused.
The standalone budget is $t=4$. In a larger program $t$ can cover the
whole private query schedule.

Let $C$ be the sum of the three explicit script meters for guard, body
and guard at index $j$ with empty counter stack. `clock_exact` identifies
this sum with the printer's state count plus its time allowance. For a
packet of $d$ bits, let $\sigma$ be `symbolWidth Bool` and $A$ be
`AddressWire.extra p`. Then

$$
\begin{aligned}
T &\le C+S+L(25P+4)+4E+3,\\
M &\le (C+1)+3(j+d+3+2C)+(\sigma+1)C\\
  &\quad +Y + P + A + D+1 + S + E .
\end{aligned}
$$

The time bound includes the physical charge and final unit of the bill.
The space bound covers every printer prefix together with the full listing,
the common register and the private workspace. `uniform` proves polynomial
growth for any polynomial private budget, and `standalone` specializes
to four. The circuit length is at most quadratic in $q$ for fixed $p$.
The printer meter is accounted for separately from circuit length.

## Full adaptive schedule

[LaneSave.lean](LaneSave.lean) combines the lane with `.select` and `.saveReply`.
`executes` and `corresponds` still require six verified engines, for
`.gate`, `.expand`, `.digest`, `.observe`, `.response` and `.restore`.
`counts` gives $4u+4$ private calls and $4(4q+2)$ shared calls plus the
respective counts of those engines. `charge` counts each guard once in
each direction. The combined polynomial bounds in `costs` retain the
source family's existing assumption that $2^{\ell(j)}$ is polynomial.
