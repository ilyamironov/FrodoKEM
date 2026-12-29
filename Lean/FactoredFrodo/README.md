# FrodoKEM byte equivalence for the extracted scalar callers

The [three byte-level theorems](CRefIetfRefinement.lean) compare the Lean interpreter's status and output buffers with a transcription of [draft-longa-cfrg-frodokem-03](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/03/), dated June 22, 2026. They cover all twelve profiles across dimensions 640, 976 and 1344, standard and ephemeral operation, and AES and SHAKE matrix generation.

**Which C source?** The extractor reads [a patched scalar snapshot](CRef_to_Lean/reference/). At [`c26753e`](https://github.com/ilyamironov/FrodoKEM/tree/c26753ef09ba63b00f37a4351ea18174f55ab891), 21 of its 48 paths differed from their counterparts in the repository root, including both KEM callers. The proof does not establish equivalence of those root sources or a compiled binary. The [source comparison](CRef_to_Lean/SOURCE.md#compare-the-checkout) reports the differences for your checkout.

The Python translation, the correspondence of native helpers to Lean operations, and the transcription of the Internet-Draft require separate review. The [execution assumptions](CRef_to_Lean/SOURCE.md#where-the-proof-starts-and-ends) include a little-endian x86-64 Linux ABI, disjoint buffers and sequential use of the bundled AES implementation. These are functional results. They give no timing or side-channel guarantee.

| Layer | Definition or proof |
|---|---|
| Algebraic FrodoKEM | Ring-valued matrices, PKE and KEM equations, with typed operations for sampling, matrix generation, encoding and hashes. [AlgebraicFrodoKEM.lean](AlgebraicFrodoKEM.lean) |
| Draft-03 algorithms | Fixed-length byte strings, §6 helpers and §7 key generation, encapsulation and decapsulation. [IetfFrodoKEM.lean](IetfFrodoKEM.lean) |
| IETF refines algebraic FrodoKEM | `Frodo.AlgebraicIetf.keygen_refines`, `encaps_refines` and `decaps_refines` interpret the bytes and instantiate the algebraic operations. [AlgebraicIetfRefinement.lean](AlgebraicIetfRefinement.lean) |
| Patched scalar C | One copy of the patched source, the reversible portability patch, the extractor, its emitted instructions, their interpreter, and helper semantics. [Source and extraction](CRef_to_Lean/SOURCE.md) · [Caller contracts](CRef_to_Lean/ReferenceAPI.lean) |
| Extracted callers refine the draft model | `Frodo.CRefIetfRefinement.keygen`, `encaps` and `decaps` compare status and output buffers with the draft model byte for byte. [CRefIetfRefinement.lean](CRefIetfRefinement.lean) |
| Composed result | `Frodo.EndToEnd.keygen`, `encaps` and `decaps` relate the extracted program to the algebraic algorithms. [FactoredFrodo.lean](FactoredFrodo.lean) |

Key generation and encapsulation compare runs on the same successful entropy draws. Encapsulation accepts every public key of the prescribed size. Decapsulation accepts independently supplied ciphertext and secret-key bytes and covers the fallback branch. The audit also checks entropy failures and the combined ephemeral key-generation and encapsulation call. All stored secret bytes are checked by the C-to-IETF proof. Interpreting a secret coefficient modulo $q$ discards its high bit in the 640 profiles. Public keys and ciphertexts round-trip exactly.

The algebraic correctness proof gives the noise identity $C-B'S=\operatorname{Encode}(\mu)+S'E+E''-E'S$ and honest KEM agreement when decoding recovers the message. [Algebraic correctness](Proofs/AlgebraicCorrectness.lean)

## Replay

The Lean package has no external Lean dependencies. Run the checks from this directory in a full checkout with Python 3.9+, pycparser, Git and a C preprocessor. The script includes the proof audit, byte fixtures, import audit, source reconstruction and extraction checks.

The [Lean known-answer test](Tests/KatCheck.lean) reads count 0 of [FrodoKEM-640-SHAKE](../../FrodoKEM/KAT/PQCkemKAT_19888_shake.rsp). It uses recorded key-generation and encapsulation tapes, checks the seed, compares all output bytes and decapsulates the ciphertext. It executes one profile with the Lean FIPS primitives. A [separate fixture check](Tests/source_scope.py) compares the seed and output digests for all twelve count-0 records with the native test manifest. Comparing fixtures executes neither the DRBG nor the KEM.

```sh
sh check.sh
```

The native regression on x86-64 Linux runs separately.

```sh
python3 CRef_to_Lean/kat/compare.py --all --cc gcc --check-alignment --compare-checkout
```

The native test compares the patched snapshot and checkout scalar builds with the same deterministic entropy tape on the first vector for each profile. [Native helper evidence](CRef_to_Lean/native-evidence/README.md) has its own replay instructions and identifies the historical solver runs.
