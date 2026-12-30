# Classical CPA test in Section 3

[`cca_joint_resources`](ClassicalGame.lean) proves the joint advantage inequality and a path bound for the **same** CPA program. It keeps the weighted failure hypothesis of [`cca_joint_compact`](../lean/ClassicalCompact.lean). [`sourceSteps`](ClassicalProfile.lean) takes the maximum depth over the finite strategy trees for all setups and public keys. This counts *all* source requests, including G₁ calls and private draws. The theorem accepts a separate proved step budget in place of that maximum.

For every setup, public key list, sample and possible CPA response, the test uses at most $N=uc$ left-or-right calls and $dg$ public re-encryption attempts. Here $u$ is the user count, $c$ the per-user challenge cap, $d$ the budget for attempted decapsulations including refusals, and $g$ the public G₂ budget. [`Safe`](Classical.lean) also bounds cumulative work and peak live storage. These bounds use a priced operation model. The formal result alone gives no CPU time or gate count for the primitives.

## How to check what was counted

1. [`controller_bound`](ClassicalBridge.lean) traverses the original oracle computation. It charges private draws, G₁, G₂, final hash, challenge and decapsulation requests, including requests that leave no node in the public flow. The exclusion check scans at most $c$ earlier ciphertexts for that user. A permitted decapsulation may read a prekey or a fallback word and then the final hash.
2. [`meter`](Classical.lean) keeps hidden challenge addresses and previous G₂ inputs in separate lists. A challenge checks both lists before the left-or-right call. A G₂ request checks the challenge list. An overlap ends this test. Keeping duplicate reads preserves the set of possible replies.
3. Every permitted decapsulation scans at most $g$ inputs. The [byte parser](ClassicalBridge.lean) extracts the message for that user and salt, if present. One public encryption per parsed entry suffices to test the ciphertext. [`respond_eq`](ClassicalBridge.lean) preserves the original choice even when multiple messages match.
4. [`profile_resources`](ClassicalProfile.lean) erases the charges and obtains the original `profileTest` as an equality of oracle programs, including its initial tape draw. The joint theorem substitutes that equality into the game before comparing advantages.

## Work and live storage

Let $a$ bound the number of source requests and $B$ be the cardinality of the common address cover `gaussRows`. [`time_coefficients` and `space_coefficients`](ClassicalProfile.lean) prove the expansions of [`Prices.time` and `Prices.space`](Classical.lean) below. Each work price must bound one indicated operation in the same unit. Storage prices use a common unit such as bits. The model charges a streaming interpreter that keeps the current source state and live logs. It does not materialize the whole branching oracle program.

| Work price | Coefficient |
| --- | ---: |
| `sourceTime`, `setupTime` | $1$ each |
| `dispatch` | $1+a$ |
| `tapeCellTime`, `fallbackTime` | $B$, $u$ |
| `draw`, `challengeDraw` | $a$, $N$ |
| `makeRow`, `leftRight` | $N+d$, $N$ |
| `compareRow` | $N(N+2g)$ |
| `lookup` | $a+d+g+dg$ |
| `append` | $a+N+g+dg$ |
| `parse`, `encrypt` | $dg$ each |
| `compareCipher` | $dc+dg$ |
| `tie` | $d$ |

| Storage price | Coefficient |
| --- | ---: |
| `sourceSpace`, `setupSpace`, `scratch` | $1$ each |
| `tapeCellSpace`, `fallbackSpace` | $B$, $u$ |
| `cipherSpace`, `rowSpace`, `messageSpace` | $N$, $N+g$, $g$ |

Use `python3 count.py --all --coefficients` to reproduce each coefficient for the paper's cases. The report separates the terms independent of $a,B$ from the two linear terms. It leaves the operation prices unset.

The source prices cover local computation, retained state and any direct access to the shared setup. Setup prices include input handling, the representation of the cover and any advice. Scratch includes counters, indexing and simultaneous temporary registers. A slot includes its own metadata. Charge enough for the longest raw input and the largest private draw, including handling that draw's distribution. Dispatch includes encoding and handoff. Row construction and parsing include obtaining the relevant public-key digest. A challenge draw includes the message and salt. The random session key uses `draw`. Charge the left-or-right interface for both messages and the reply. The CPA challenger supplies its own encryption.

## Two costs that affect interpretation

**Full tape.** For standard profiles put $\ell=8\,\mathrm{secBytes}$. [`tape_size`](ClassicalProfile.lean) gives $2^{\ell(u+5B)}$ equiprobable tapes. Four functions supply the digest, encryption seed, final hash and prekey. Their widths are $\ell,2\ell,\ell,\ell$ bits per address, plus one $\ell$-bit fallback per user. [`gaussRows_floor`](ClassicalGame.lean) proves $B\ge 2^{4\ell}$ because the cover includes every digest, message and salt concatenation. Even at level 640 the literal representation includes at least $2^{512}$ addresses. A lazy implementation would need a distributional equivalence proof and its own lookup and storage bounds.

**Choice among matches.** The existing reply uses Lean's `Classical.choose`. Picking the first hit could change the program. [`tieTable_correct` and `tieTable_size`](ClassicalProfile.lean) give a nonuniform alternative with exactly $(2^\ell+1)^g$ indices. Pad the candidate sequence to length $g$ with empty entries and look up the specified optional message. If using this construction, include the table in setup storage, index workspace in scratch, and padding and lookup in `tie`. The proof gives no efficient algorithm for producing that advice. Both the full tape and the tie table describe particular representations. Neither size is a lower bound for all implementations.
