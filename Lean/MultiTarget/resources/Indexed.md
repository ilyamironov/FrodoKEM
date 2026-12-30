# Indexed classical CPA test

[**`cca_joint_indexed`**](IndexJoint.lean) proves the Section 3 inequality for the indexed test on the standard profiles. The theorem identifies its output with the bit returned by [the measured interpreter](IndexMeasure.lean). It retains the [lazy test’s weighted failure premise](Lazy.md) on `Lazy.analysisRows`. The selector, the separate one-shift reduction and the challenger’s own computation are outside this cost bound.

## What changed

Let $u$ be the number of users, $c$ the challenge cap per user, $g$ the public $G_2$ query budget and $d$ the decapsulation budget. The test first reads the public-key digest of each user and groups the user indices by digest. Let $m$ be the largest group size.

* A public derivation query checks for an overlap with a hidden challenge. If execution continues, the test looks up the full query in the random-oracle cache. For a well-formed address, it re-encrypts for **each** user in the digest group. The [answer index](IndexUpdate.lean) retains the least matching address for each user, ciphertext body and salt. A private cache hit alone never creates a public record.
* A decapsulation checks the replay index and reads the answer index. On a miss it uses the user's fallback. On a hit it gets the prekey from the cached address. Neither path re-encrypts.
* A challenge checks the user's counter and tests two sets for overlaps. Repeated ciphertexts count toward the cap even if they use the same replay entry. [`program_quota`](IndexQuota.lean) bounds requests separately for each user.

The scan can make $dg$ re-encryptions. [`stream_fits`](IndexCosts.lean) bounds the indexed phase by $gm$, including repeated queries. Distinct digests give at most $g$ by `single_bucket`. The joint theorem uses $m=u$ for its unconditional budget. Indexing can cost more when $d<m$, especially if no decapsulation is attempted. For $g=d=2^{64}$ and $u=2^{32}$, the respective ceilings are $2^{128}$ for scanning, $2^{96}$ for indexing and $2^{64}$ for indexing with distinct digests.

[`fixed_program`](IndexExact.lean) proves equality for every fixed random function. This includes duplicate public keys, digest collisions, ambiguous matches and malformed addresses. The [overlap checks](IndexState.lean) need at most one bit beyond the width of a valid derivation address. The [oracle cache](IndexCache.lean) uses all bits, even on malformed inputs. [`shared_eq`](IndexProfile.lean) lifts the equality through the CPA challenge game and joint setup, including failure outcomes.

## Time and storage

Let $a$ bound ordinary source requests, including private draws and refused attempts, and $b$ bound tagged expansion reads by the source. The source supplies [one interaction for every expansion table](SharedClassical.lean). Its own time $T_A$ and space $S_A$ include the public inputs, any advice, private computation and private randomness.

Use these bit lengths from [the profile encodings](IndexParse.lean).

| Symbol | Width |
| --- | --- |
| $U$ | User index, $\lceil\log_2 u\rceil$ for positive $u$, zero for $u=0$ |
| $Z$ | Message, digest or key, $8\,\mathrm{secBytes}$ |
| $B$ | User index, ciphertext body and salt together |
| $H$ | Derivation address, consisting of digest, message and salt |
| $W$ | Maximum of the source hash-input bound, public-key width, final-hash input width and $H$ |

[`profile_width`](IndexWidth.lean) proves the bound on $W$ for arbitrary replies. Put $L=5a+u+1$. This pays for the initial fallback draw, $u$ digest reads and at most five [tree actions](IndexStream.lean) per source request. For one encryption, let $E$ denote work and $F$ denote scratch space. The [baseline bounds](IndexPoly.lean), with $m=u$ in [`experiment_bound`](IndexReport.lean), are

$$
\begin{aligned}
T &\le T_A + u(5Z+16) + a(64+10U+12B+20H+3Z) \\
  &\quad + (5W+8+12Z)L + 1 + gm(5B+H+8+E), \\
S &\le S_A + u(4+2Z) + a(U+B+H+3) + (2W+1+5Z)L \\
  &\quad + gm(B+1) + F + 4(W+U+B+H+2Z+1).
\end{aligned}
$$

Time counts [controller operations](IndexPlan.lean), trie visits, key packing, sampling and public encryption. A [trie](IndexTrie.lean) fetch on $w$ bits costs $w+1$ and an update costs $2w+1$. The cache charges at most one insert per miss. A fresh cell uses $5Z$ fair bits. [`fair_eq`](IndexProfile.lean) verifies the fair-bit cache sampler inside the CPA game. [`Draw.laws`](IndexDraw.lean) also covers fallback, message, salt and key draws. The time allowance reserves a complete challenge draw even for an aborted challenge.

Space counts constant-size records for trie nodes, references and counters, and one slot per reserved bit of payload or scratch. It includes key bits as well as trie paths. All candidates for the same query can point to one address. Only the current indices stay live. The counters used to measure the program, such as the differences of tree sizes, disappear when the program is erased. The model assumes random access to serialized inputs, word-sized indices and counters, and reuse of the encryption workspace. It gives no bound on the heap or running time of Lean's evaluator.

## Primitive costs

[The encryption service](IndexEncryption.lean) computes the specified FrodoPKE ciphertext. The model counts fixed-width [scalar and array operations](IndexEncryptionOps.lean), a tagged expansion call, [public generator requests](IndexEncryptionGen.lean) and byte traffic. The AES interface accepts a key and one block per call. The SHAKE128 interface expands one row per call. [`standard_prices`](IndexServices.lean) checks the following numbers in Lean.

| Profile | AES work | AES blocks | SHAKE work | SHAKE rows | Workspace bits, either generator |
| --- | ---: | ---: | ---: | ---: | ---: |
| 640 | 18,758,754 | 51,200 | 17,081,314 | 640 | 13,253,000 |
| 976 | 42,981,202 | 119,072 | 39,070,370 | 976 | 31,365,096 |
| 1344 | 80,750,978 | 225,792 | 73,325,378 | 1,344 | 59,015,400 |

These are model units. For implementation-specific prices, [`priced_bound`](IndexServices.lean) adds the cost of each expansion call, public generator call and CPA request beyond the interface charges, plus a workspace allowance. It conservatively permits a separate expansion per encryption. [`experiment_access`](IndexJoint.lean) proves the sharper $b+g$ tagged-read bound for the same tree. The [shared-row implementation](IndexShared.lean) reads one row for a nonempty group and reuses it for every owner. Malformed inputs and empty groups need no expansion.

[`polynomial`](IndexFamily.lean) proves polynomial time and space for the priced bounds when the source costs, $u,a,b,g$, source hash-input width and service prices are polynomial. The cap need not be polynomial because the number of CPA requests is bounded by both $uc$ and $L$. This result ranges over the finite Frodo profiles. [`time_poly` and `space_poly`](IndexPoly.lean) also allow varying widths and encryption costs with separate polynomial bounds.
