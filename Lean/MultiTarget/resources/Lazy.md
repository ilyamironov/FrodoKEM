# Classical sampling on demand

[`cca_joint_lazy`](LazyJoint.lean) proves the Section 3 bound for a test that starts with an empty cache. A cache entry holds one bit-string address and the digest, encryption seed, final hash and prekey at that address. On the first request the test samples all four fields independently. Later requests at the same address reuse the entry, including across users. Each user also has an independent fallback word. The tagged Frodo expansion table used by encryption is a [separate shared oracle](Shared.lean).

The [indexed version](Indexed.md) maintains the same answer as the scan. [`shared_eq`](IndexProfile.lean) equates the CPA outcome distributions and [`cca_joint_indexed`](IndexJoint.lean) uses the first premise below.

## Which game is covered?

| Theorem | Finite set in the weighted failure premise | Access during the test |
| --- | --- | --- |
| [`cca_joint_lazy`](LazyJoint.lean) | `analysisRows` includes `gaussRows` and all possible test addresses | No set or membership test |
| [`cca_joint_guarded`](LazyGuard.lean) | The original `gaussRows` | Decide membership before each lookup and use the original defaults outside the set |

The first theorem instantiates the weighted reduction on a larger common cover. It requires the weighted bound for that cover. There is no assumption that the weighted average is invariant under extending a tape. The second theorem retains the exact weighted premise of [`cca_joint_compact`](../lean/ClassicalCompact.lean). Its membership cost must be justified separately. Neither test samples the full eager tape.

[`run_mass`](LazyLaw.lean) proves the coupling after any cache history. Complete the cache with independent entries for unread addresses. A hit reads the existing value. On a miss, exchanging one unused entry with a fresh draw preserves the uniform distribution of the completed table. The proof allows future addresses to depend on earlier draws, replies and ciphertexts.

[`stream_exact`](LazyStream.lean) identifies the fixed-table interaction with the existing public-flow tester. It includes replay refusal, both overlap checks, over-cap termination and the matching rule on decapsulation. [`game_eq`](LazyTest.lean) transfers the equality through the actual CPA challenger. [`shared_eq`](LazyJoint.lean) and [`guarded_shared`](LazyGuard.lean) equate the full outcome distributions, including failure, after averaging over the joint setup. [`program_quota`](LazyGuard.lean) bounds challenges on every branch by the original per-user allowance.

## Resources and premises

Let $a$ bound all source requests on a path, including private draws, refusals and excess attempts. The default [`sourceSteps`](ClassicalProfile.lean) takes a finite maximum. A polynomial claim requires a polynomial bound on $a$. The initial fallback draw counts once. A challenge uses at most five actions for message, salt, digest, left-or-right call and session key. A permitted decapsulation uses at most three cache reads. Thus $n=5a+1$ suffices even when a read hits an existing entry.

| Charge | Work | Live storage |
| --- | --- | --- |
| [Cache](LazyCore.lean) | $r(n+1)^2$ | $w(n+1)$ |
| [Local traversal](LazyLocal.lean) | $\mathrm{localPrice}(p,c)(a+1)^2$ | $\mathrm{localWidth}(p,s)(a+1)$ |

[`Checked`](LazyCore.lean) follows the actual list lookup, charging up to one comparison per live entry and adding an entry only on a miss. At most $n$ entries exist at once. Use a work price $r$ covering a comparison, or dispatch with one fresh cell draw and insertion. A slot of width $w$ must cover the longest address, metadata and all four fields. For standard profiles the payload is $5\ell$ bits with $\ell=8\,\mathrm{secBytes}$. The extra slot allows a temporary entry.

[`local_checked`](LazyLocal.lean) follows every source request before deterministic transitions are folded away. Here $p$ is the [primitive price record](Classical.lean), $c$ the per-user cap and $s$ the stored encryption seed width. Charge for the replay scan of up to $c$ ciphertexts, message and salt sampling, private draws, parsing, comparisons, public re-encryption, choosing a matching row and the CPA interface. The local storage bound includes the hidden and public logs, stored coins and a conservative allowance for candidate storage. [`answer`](LazyFlow.lean) uses one previously stored seed per public entry. Include access to the shared expansion oracle in the encryption price.

Add source and setup work, and the cost of generating $u$ fallback words for $u$ users. Reserve source space, setup space, scratch, $u$ fallback words and $uc$ replay slots. Charge for input handling, temporary registers and any advice in those terms. The cache and local bounds use the same work unit and the same storage unit. The source and each primitive need their own cost bounds.

## Multiple matches

The reference returns the lexicographically least address that passes public re-encryption, or no address if all entries fail. [`answer_eq`](LazyFlow.lean) proves that the single-pass implementation agrees with this specification, including when distinct messages match. Reordering or duplicating a recorded query leaves the answer unchanged. The implementation retains a single optional address. It never needs a table of choices.

[`profile_answer_cost`](LazyLocal.lean) bounds the comparison work on a log of $g$ entries by $g(8(2\,\mathrm{secBytes}+\mathrm{saltBytes})+1)$ inspected bit positions. The `decTime g` charge covers the comparisons, constructing each candidate row, retaining the current minimum and returning the answer. [`first_on_clean`](LazyGuard.lean) records the special case in which all parsed entries decrypt correctly. Then every match carries the same message and the first match suffices.
