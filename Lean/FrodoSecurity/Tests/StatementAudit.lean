import FrodoSecurityClaims
import Selector
import FactoredFrodo
import Proofs.AlgebraicCorrectness
import Proofs.ResidueLaws
import Lean.Util.FoldConsts
import Lean.Meta.Transform

/-! Regression checks for the classical reductions and an independent
walk of the underlying axiom dependencies. A proof of legality may
be existential. A Boolean branch selects between specified algorithms.
An arbitrary existentially quantified solver must fail this check.
The separate release policy also checks choice sites. -/
open Lean Meta Elab Command
namespace StatementAudit

/-- Read terms directly, without relying on the precomputed axiom cache. -/
private def auditAxioms (env : Environment) (roots : Array Name) : CommandElabM Unit := do
  let mut seen : NameHashSet := {}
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
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"Independent traversal of {roots.size} safe declarations reached {axioms.toList}."

/-- Walk the logical shape, not the arithmetic on either side of a bound.
This is a syntactic regression check, not a cost proof. -/
private partial def checkConclusion (name : Name) (t : Expr) (fuel := 256) : MetaM Unit := do
  if fuel == 0 then throwError "{name}: statement audit exceeded its unfolding budget"
  let visit := fun e => checkConclusion name e (fuel - 1)
  let t := t.consumeMData.headBeta.consumeMData
  if let .letE _ _ v b _ := t then return ← visit (b.instantiate1 v)
  if let .forallE _ ty b _ := t then
    if b.isConstOf ``False && (← isProp ty) then return ← visit ty
    return ← forallBoundedTelescope t (some 1) fun _ body => visit body
  match t.getAppFnArgs with
  | (``Exists, #[ty, body]) =>
    if ← isProp ty then visit ty
    else unless (← whnfD ty).isConstOf ``Bool do
      throwError "{name} quantifies over an unrestricted witness of type {ty}"
    withLocalDeclD `w ty fun w => visit (body.beta #[w])
  | (``Nonempty, _) => throwError "{name}: hidden Nonempty witness"
  | (``And, #[l, r]) | (``Or, #[l, r]) | (``Iff, #[l, r]) => visit l; visit r
  | (``Not, #[p]) => visit p
  | (``Eq, #[.sort .zero, l, r]) => visit l; visit r
  | (n, args) =>
    if [``Eq, ``HEq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``True, ``False].contains n then return
    if n == ``ite || n == ``dite then
      for arg in args do
        lambdaTelescope arg fun _ body => do
          if ← isProp body then visit body
      return
    match (← getEnv).find? n with
    | some (.inductInfo i) =>
      for ctor in i.ctors do
        let c := mkAppN (mkConst ctor t.getAppFn.constLevels!) (args.extract 0 i.numParams)
        forallTelescope (← inferType c) fun fields _ => do
          for field in fields do
            let ty ← inferType field
            unless ← isProp ty do throwError "{name}: hidden data field in {n}"
            visit ty
    | some ci =>
      if !ci.isTheorem && ci.hasValue (allowOpaque := true) then
        let v := ci.instantiateValueLevelParams! t.getAppFn.constLevels! (allowOpaque := true)
        visit (v.beta args)
    | none => pure ()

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
    if modules.any (·.isPrefixOf m) then
      if ci.isAxiom then throwError "Project axiom {name} in {m}"
      if ci.isUnsafe || ci.isPartial then continue
      safe := safe.push name
      if ci.isTheorem then thms := thms + 1
  if thms == 0 then throwError "Empty theorem inventory"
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
    let some (.thmInfo ci) := env.find? claim | throwError "Missing theorem {claim}"
    liftTermElabM do
      -- averagedRule specifies the two column-gap hypotheses, not the final
      -- inequality. Every other algorithm must survive in the actual result.
      let type ← Core.betaReduce (← zetaReduce ci.type)
      let target := if construction == ``GHSFrodo.averagedRule then type else type.getForallBody
      unless target.getUsedConstants.contains construction do
        throwError "The statement of {claim} no longer names {construction} in the expected position"
  logInfo m!"Checked {expected.size} explicit references to reduction algorithms."
  logInfo m!"Checked {checks.size} reduction statements. Independent roots include {thms} theorems."
end StatementAudit
