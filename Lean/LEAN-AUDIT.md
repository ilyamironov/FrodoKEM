# Lean verification and code review

[Build instructions](BUILD.md) · [FrodoKEM claims](FrodoSecurity/SECURITY-CLAIMS.md) · [GHS25 comparison](GHS25/README.md) · [Selection assumptions](GHS25/SELECTOR.md)

## Scope and results

The three sibling packages contain 1,311 library modules and six test modules. The inventory includes the selector audit entry point. The [optional modern VCVio experiment](Extras/VCVio-1a771a60) uses a different upstream tree and is outside these counts.

The [ordinary audit](FrodoSecurity/Tests/AuditAllDeclarations.lean) and [selector audit](FrodoSecurity/Selector.lean) check private and generated declarations. They permit only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. Cryptographic assumptions, simulation requirements and numerical inputs appear as hypotheses or external calculations.

| Check on Lean 4.36.0 | Result |
| --- | --- |
| [Frodo security claims](FrodoSecurity/FrodoSecurityClaims.lean) | 12,269 theorems in the imported `Frodo.Security` namespace |
| Ordinary audit | 36,329 declarations in 1,219 modules |
| [Generic GHS25](FrodoSecurity/SecurityProofs/Claims/GHS.lean) | 5,024 declarations, including 2,966 theorems and 124 required names |
| [FrodoPKE application](FrodoSecurity/SecurityProofs/GHSFrodo/Audit.lean) | 575 declarations, including 390 theorems, plus 3,130 supporting declarations. The audit requires 131 public and 95 private source theorem names in 49 modules. |
| Selector audit | 2,099 declarations, including 1,212 theorems in 91 modules |

The selector audit includes [the classical explicit-rejection reduction](FrodoSecurity/Selector/ExplicitCCA.lean) and [its application to FrodoPKE](FrodoSecurity/Selector/ExplicitFrodo.lean).

The [kernel replay](GHS25/Replay.lean) reads the serialized declarations and checks their proof terms with Lean's kernel. It reports declarations shared with imports and checks additional proof terms for the same name under fresh names. Replay excludes unsafe or partial declarations and fails if any excluded declaration is a theorem.

| Replay inventory | Modules | Distinct declarations checked | Theorems checked | Excluded | Excluded theorems |
| --- | ---: | ---: | ---: | ---: | ---: |
| Complete library | 1,311 | 37,954 | 22,144 | 468 | 0 |
| [GHS25 and FrodoPKE](GHS25/modules.txt) | 237 | 5,538 | 3,368 | 75 | 0 |
| [Selection, explicit rejection and shared expansion](GHS25/selector-modules.txt) | 91 | 2,094 | 1,215 | 8 | 0 |

These checks overlap. The declaration audit uses module attribution in the imported environment. The replay uses the serialized contents of the selected modules. A generated equation theorem can occur in multiple modules, so the counts differ.

## Redundancy and unused code

The [dependency exporter](FrodoSecurity/Tests/DeclarationDependencies.lean) now covers all three packages, including the selector library. It found 38,420 declarations and 354,365 references between local declarations in their elaborated types and bodies. All referenced names resolved. Fourteen modules consist of imports or audit commands and contribute no declaration of their own.

The [review script](FrodoSecurity/Tests/review_dependencies.py) checks both inventories against the source files and checks the selector replay list against the explicit imports. It looks for private definitions and theorems with neither an elaborated caller nor a source reference outside their declaration. The final scan returned no such candidates. This conservative check cannot establish that every declaration is needed. Typeclass inference, simplification, generated declarations and downstream users can all affect reachability.

The earlier cleanup removed 13 unused private lemmas and two redundant private instances. The [Figure 5 budget proof](FrodoSecurity/SecurityProofs/Figure5/OneChallengeFormBudget.lean) now uses the surviving imports. The cleanup also consolidated the following proofs.

- [Auxiliary random oracles](FrodoSecurity/SecurityProofs/AppendixC/STBaseINDCache.lean) use one cache simulation. The message–salt result specializes the arbitrary-address result. The old GHS25 import path still works.
- [Quantum union bounds](FrodoSecurity/SecurityProofs/Quantum/Union.lean) use the same scalar estimate for the circuit and the three measured-tree arguments.
- [Reversible query plans](FrodoSecurity/SecurityProofs/GHSFrodo/QueryPlan.lean) supply the [selector](FrodoSecurity/Selector/Multiplex.lean) with the gate calculus and its realization proof. `Multiplex.Calls` and `Multiplex.Reversible` are now abbreviations. Constructors and common eliminators are re-exported. Metaprograms that refer to generated declarations by exact name should use `Frodo.Security.GHSFrodo.Reprogram`.
- [Probability laws](FrodoSecurity/SecurityProofs/Shared/PMFLaws.lean), classical selection averages and [shifted column estimates](FrodoSecurity/Selector/Column.lean) are shared across proofs. The [one-key result](FrodoSecurity/Selector/PublicFailure.lean) supplies a filter mass bound to the same estimate as the multi-user proof.

The C model and IETF specification retain independent byte-codec proofs. Their [import check](FactoredFrodo/Tests/imports.py) enforces the separation. The [lattice](FrodoSecurity/Tests/LatticeBlockCompatibility.lean) and [model](FrodoSecurity/Tests/ModelCompatibility.lean) tests check the shared interfaces. Public theorem entry points, vendored sources and [native evidence](FactoredFrodo/CRef_to_Lean/native-evidence/README.md) remain available even when no other library module refers to them.

## Reproduce the dependency review

After building, run from `Lean/FrodoSecurity`. The complete [check script](check.sh) runs these steps automatically.

~~~sh
tmp=$(mktemp -d)
export FRODO_AUDIT_DEPS_OUT="$tmp/dependencies.tsv"
lake env lean Tests/DeclarationDependencies.lean
python3 -B Tests/review_dependencies.py "$FRODO_AUDIT_DEPS_OUT" --modules-out "$tmp/modules.txt"
lake env lean --run ../GHS25/Replay.lean "$tmp/modules.txt"
~~~

Inspect every candidate in context before removing it. The review also compared the graph with unused simplifier arguments, then rechecked the affected files and their public declarations.
