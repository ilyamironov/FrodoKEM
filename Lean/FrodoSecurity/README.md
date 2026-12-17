# FrodoKEM security proofs

The [multi-target security note](../MultiTarget/FrodoKEM-CCA-CPA-theorems.pdf) gives the classical and quantum CCA-to-CPA bounds for salted FrodoKEM. Its [proof guide](../MultiTarget/README.md) identifies the Lean statements, numerical inputs and remaining written arguments.

For related Figure 5 results see [the classical Gaussian switch and duplicate-key bound](GAUSSIAN-SWITCH.md) and [the adaptive quantum reduction](../DEPTH-SENSITIVE-CCA.md). Both retain the multi-target PKE game.

Start with the [annotated published paper](../FrodoKEM-annotated-claims.pdf). Select a highlighted statement to open its verification note, which identifies the checked result, any change of scope, and the corresponding Lean declarations. [SECURITY-CLAIMS.md](SECURITY-CLAIMS.md) indexes the corresponding Lean declarations; [VerificationNotes](../VerificationNotes/README.md) contains the typesetting source and PDF rebuild instructions.

[GHS25 in Lean](../GHS25/README.md) compares the [published and verified bounds](../GHS25/GHS25.pdf) for Theorems 5–8. The [FrodoPKE application](../GHS25/SELECTOR.md) covers the classical and quantum selector assumptions for all three profiles.

[FrodoPaperTheorems.lean](FrodoPaperTheorems.lean) groups results corresponding to Theorems 1–5 under `Frodo.Security.Paper`. The [audit response](../LEAN-AUDIT.md) identifies the conditional results and changed theorem names. To inspect the classical and quantum multi-user Figure 5 statements, run the following in Lean.

```lean
import FrodoPaperTheorems

#check Frodo.Security.Paper.Theorem1.many
#check Frodo.Security.Paper.Theorem2.multi_ext_to_lwe
```

The [chapter imports](SecurityProofs/Claims) collect the proofs and the [claims target](FrodoSecurityClaims.lean) checks the transitive axioms of the security theorems. The library and selector audits include private and generated declarations. All allow only `propext`, `Classical.choice`, and `Quot.sound`. Cryptographic assumptions and oracle promises appear in the statements, not as Lean axioms.

## Build

Keep the three Lean packages together under `Lean/` in the full repository. The official known-answer test reads the response file under `FrodoKEM/KAT/`. See [BUILD.md](../BUILD.md) for exact pins and C replay prerequisites. `FrodoSecurity` imports the sibling [FactoredFrodo](../FactoredFrodo/README.md) package for the algorithms, byte formats and C refinements, and [VCVioCore](../VCVioCore/ATTRIBUTION.md) for the oracle model. The `lean-toolchain` files pin Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib v4.36.0 and its dependencies.

```sh
cd FactoredFrodo
sh check.sh
cd ../FrodoSecurity
lake exe cache get
lake build
lake env lean Tests/AuditAllDeclarations.lean
```

To reproduce the numerical tables and the one-key failure bounds, run these commands in `FrodoSecurity`:

```sh
python3 Numerics/CheckedNumerics.py
python3 Numerics/FailureBounds.py --python
```
