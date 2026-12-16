import FO
import Lean.Util.CollectAxioms

/-! Inspect the main claims and check the transitive axiom dependencies of
every theorem in the FO import closure. Run after building the library. -/

#check FO.Poly.polynomial_security
#check FO.Poly.trial_eq
#check FO.Poly.execution_time
#check FO.Poly.priced_bound
#check FO.Poly.polynomial_family
#check FO.Poly.hardware_iso
#check FO.Poly.online_correct

#print FO.Poly.timeBound
#print FO.Poly.coinExtra
#print FO.Poly.decapExtra
#print axioms FO.Poly.polynomial_security
#print axioms FO.Poly.polynomial_family

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`FO).isPrefixOf mod then continue
    for ci in data.constants do
      if !ci.isTheorem || names.contains ci.name then continue
      names := names.insert ci.name
      for ax in ← collectAxioms ci.name do
        unless permitted.contains ax do
          throwError "{ci.name} depends on the unexpected axiom {ax}"
  unless names.contains `FO.Poly.polynomial_security do
    throwError "The audit did not reach the main theorem"
  logInfo m!"Axiom check passed for {names.size} distinct FO theorems."
