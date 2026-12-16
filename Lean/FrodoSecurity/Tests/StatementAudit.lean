import FrodoSecurityClaims
import Selector
import FactoredFrodo
import Proofs.AlgebraicCorrectness
import Proofs.ResidueLaws
import Lean.Util.FoldConsts

/-! Regression checks for the classical reductions and an independent
walk of the underlying axiom dependencies. A proof of legality may
be existential. A Boolean branch selects between specified algorithms.
An arbitrary existentially quantified solver must fail this check. -/
open Lean Meta Elab Command
namespace StatementAudit

/-- Read terms directly, without relying on the precomputed axiom cache. -/
private def edges (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
  | .defnInfo v => v.value.getUsedConstants
  | .thmInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray
  | _ => #[]

private def auditAxioms (env : Environment) (roots : Array Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Missing dependency {name}"
    if ci matches .axiomInfo _ then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected reachable axiom {name}"
      axioms := axioms.insert name
    for dep in edges ci do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"Independent traversal of {roots.size} safe declarations reached {axioms.toList}."

/-- Inspect conclusions under parameters, proof binders, lets and pairs.
This is a syntactic guard on the listed statements, not a cost proof. -/
private partial def checkConclusion (name : Name) (t : Expr) : MetaM Unit := do
  let t := t.headBeta.consumeMData
  if t.isLet then
    return ← checkConclusion name (t.letBody!.instantiate1 t.letValue!)
  if t.isForall then
    return ← forallTelescope t fun _ body => checkConclusion name body
  match t.getAppFnArgs with
  | (``Exists, #[ty, body]) =>
    unless ty.isConstOf ``Bool || (← isProp ty) do
      throwError "{name} quantifies over an unrestricted witness of type {← ppExpr ty}"
    withLocalDeclD `w ty fun w => checkConclusion name (body.beta #[w])
  | (``And, #[l, r]) => checkConclusion name l; checkConclusion name r
  | _ => pure ()

open Frodo.Security in
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
run_cmd do
  let env ← getEnv
  let modules := #[`SecurityProofs, `FrodoSecurityClaims, `FrodoPaperTheorems, `Selector,
    `FactoredFrodo, `AlgebraicFrodoKEM, `IetfFrodoKEM, `AlgebraicIetfRefinement,
    `CRefIetfRefinement, `CRef_to_Lean, `Common, `Proofs, `ToMathlib, `VCVio]
  let mut safe := #[]
  let mut thms : Nat := 0
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    if modules.any (·.isPrefixOf m) && !ci.isUnsafe && !ci.isPartial then
      safe := safe.push name
      if ci.isTheorem then thms := thms + 1
  auditAxioms env safe
  let checks := #[
    ``Lemma2.paper_bound, ``Lemma2.paper_bound_salted, ``Lemma2.paper_bound_unrestricted,
    ``Lemma4.multiuser_owPCA, ``Lemma4.one_challenge_printed, ``Lemma4Tight.tight_multiuser_base_IND,
    ``Theorem1TightEq3.tight_eq3_same_law, ``Theorem1TightEq3.tight_eq3_distribution_switch,
    ``Theorem1TightFrodo.tight_frodo_cca_same_law_matrix_lwe,
    ``Theorem1TightFrodo.tight_frodo_cca_eq3_matrix_lwe,
    ``Theorem1TightFrodo.tight_frodo_cca_profile_uniform_secret,
    ``GHS.Theorem7.exists_base_adversary, ``GHS.Theorem7.one_challenge, ``GHS.Theorem7.per_user,
    ``GHS.Theorem7.per_user_direct, ``GHS.Theorem7.paper_bound, ``GHS.Theorem7.point_bound,
    ``GHS.Theorem7.public_witness, ``GHS.Theorem7.one_per_user, ``GHS.Theorem8.printed,
    ``GHS.Theorem8.printed_with_budget, ``GHS.Theorem8.printed_same_budget,
    ``GHS.Theorem8.fixed_budget, ``GHS.Theorem8.collision_control,
    ``GHS.Theorem8.exists_multiuser_owPCA, ``GHS.Theorem8.multiuser_to_base_IND,
    ``GHS.Theorem8.exists_point_owPCA, ``GHS.Theorem8.one_challenge,
    ``GHS.Theorem8.point_to_indCPA, ``GHS.Theorem8.extraction_to_indCPA,
    ``GHS.Theorem8.repaired, ``GHS.Theorem8.printed_of_batch,
    ``GHS.Theorem8.simultaneous, ``GHS.Theorem8.paper_bound,
    ``GHS.Theorem8.simultaneous_to_indCPA, ``GHS.indCCA_to_indCPA,
    ``GHS.ClassicalExplicit.to_indCPA, ``GHSFrodo.explicit_fresh_selector,
    ``GHS.Theorem8.direct_selected, ``GHS.Theorem8.direct_with_fee, ``GHS.Theorem8.direct_average,
    ``GHSFrodo.classical_fresh_selector, ``GHSFrodo.classical_seeded_selector,
    ``GHSFrodo.classical_counted_xof, ``GHSFrodo.classical_xof_selector,
    ``Figure5Matching.reference_to_cpa, ``Figure5Matching.residual_to_cpa,
    ``Figure5Matching.cca_to_cpa, ``Figure5Matching.cca_to_cpa640,
    ``Figure5Matching.reference_shared, ``Figure5Matching.cca_shared,
    ``Figure5Matching.cca_shared_weighted, ``Figure5Matching.cca_ideal640,
    ``Figure5Matching.cca_ideal640_weighted, ``Figure5Matching.cca_selector640,
    ``Figure5Matching.cca_selector640_bits, ``Figure5Matching.cca_selector640_certified,
    ``Figure5Matching.cca_stat640, ``Figure5Matching.cca_column640,
    ``Figure5Matching.cca_column640_bits]
  for n in checks do
    let some ci := env.find? n | throwError "Missing statement {n}"
    unless ci.isTheorem do throwError "Expected theorem {n}"
    liftTermElabM do checkConclusion n ci.type
  -- A change to an opaque existential or a constant, unrelated solver
  -- should also fail when it removes these named constructions.
  let expected := #[
    (``Lemma4Tight.tight_multiuser_base_IND, ``Lemma4Tight.tightSolver),
    (``Theorem1TightEq3.tight_eq3_same_law, ``Lemma2.winTest),
    (``Theorem1TightEq3.tight_eq3_same_law, ``Lemma2.hitTest),
    (``Theorem1TightFrodo.tight_frodo_cca_profile_uniform_secret, ``Theorem1TightFrodo.baseTestToAdaptive),
    (``GHS.Theorem7.exists_base_adversary, ``GHS.Theorem7.rowTest),
    (``GHS.Theorem8.printed, ``GHS.Theorem8.printedSolver),
    (``QuantumMultiSecurity.one_tester, ``QuantumMultiSecurity.chooseTester),
    (``GHSFrodo.classical_counted_xof, ``GHS.Theorem8.selectorTest),
    (``GHSFrodo.classical_counted_xof, ``GHSFrodo.averagedRule),
    (``Figure5Matching.cca_stat640, ``Figure5Matching.selectorTest),
    (``Figure5Matching.cca_column640, ``Figure5Matching.selectorTest)]
  for (claim, construction) in expected do
    let some ci := env.find? claim | throwError "Missing statement {claim}"
    unless ci.type.getUsedConstants.contains construction do
      throwError "The type of {claim} no longer names {construction}"
  logInfo m!"Checked {expected.size} explicit references to reduction algorithms."
  logInfo m!"Checked {checks.size} reduction statements. Independent roots include {thms} theorems."
end StatementAudit
