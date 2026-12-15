import Selector.Actual
import Selector.ActualFrodo
import Selector.Analysis
import Selector.Base
import Selector.Budget
import Selector.CCA
import Selector.Cache
import Selector.CacheUnitary
import Selector.ClassicalAverage
import Selector.ClassicalBudget
import Selector.ClassicalCCA
import Selector.ClassicalCompile
import Selector.ClassicalCounted
import Selector.ClassicalDirect
import Selector.ClassicalEmpirical
import Selector.ClassicalExtract
import Selector.ClassicalFresh
import Selector.ClassicalImplementation
import Selector.ClassicalMix
import Selector.ClassicalModel
import Selector.ClassicalPath
import Selector.ClassicalPlan
import Selector.ClassicalPlant
import Selector.ClassicalProcedure
import Selector.ClassicalRandom
import Selector.ClassicalReal
import Selector.ClassicalReference
import Selector.ClassicalResult
import Selector.ClassicalRewards
import Selector.ClassicalSeeded
import Selector.ClassicalTable
import Selector.ClassicalTransfer
import Selector.ClassicalVisits
import Selector.ClassicalWatch
import Selector.ClassicalWeights
import Selector.ClassicalXOF
import Selector.Column
import Selector.Concrete
import Selector.Decode
import Selector.Envelope
import Selector.ExplicitAverage
import Selector.ExplicitBridge
import Selector.ExplicitCCA
import Selector.ExplicitCharge
import Selector.ExplicitCompiler
import Selector.ExplicitCoupling
import Selector.ExplicitExperiment
import Selector.ExplicitFrodo
import Selector.ExplicitGame
import Selector.ExplicitInvariant
import Selector.ExplicitROM
import Selector.ExplicitSelection
import Selector.ExplicitStep
import Selector.ExplicitTotal
import Selector.ExplicitVisits
import Selector.FilterBias
import Selector.Final
import Selector.ForkCache
import Selector.ForkG
import Selector.ForkGame
import Selector.ForkIndex
import Selector.ForkMux
import Selector.ForkOutput
import Selector.ForkPrefix
import Selector.ForkRead
import Selector.ForkSearch
import Selector.ForkSequence
import Selector.Frequency
import Selector.Frodo
import Selector.Hiding
import Selector.Holder
import Selector.Logical
import Selector.Multiplex
import Selector.OnePass
import Selector.Price
import Selector.Product
import Selector.Profile
import Selector.PublicCircuit
import Selector.PublicFailure
import Selector.PublicLaw
import Selector.Response
import Selector.Sampler
import Selector.Scale
import Selector.Search
import Selector.Seed
import Selector.SeedPrefix
import Selector.SelectorPrice
import Selector.Shift
import Selector.Single
import Selector.Source
import Selector.TapeLaw

/-! # GHS25 selector and expansion query audit

The module manifest is also replayed separately by GHS25/Replay.lean.
The check below includes private and generated declarations. -/

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let modules := env.header.moduleNames.filter (fun n => (`Selector).isPrefixOf n)
  let mut seen : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mdl := env.header.moduleNames[idx.toNat]!
    unless (`Selector).isPrefixOf mdl do continue
    checked := checked + 1
    if info.isTheorem then theorems := theorems + 1
    for ax in (← Lean.collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name} from {mdl}"
      seen := seen.insert ax
  -- Every transitive selector module must also be imported explicitly here.
  -- Tests/review_dependencies.py checks those imports against disk and the replay list.
  let direct := (env.header.imports.map (·.module)).filter (fun n => (`Selector).isPrefixOf n)
  unless modules.size == direct.size && modules.all direct.contains && theorems > 0 do
    throwError "Incomplete selector inventory with {modules.size} modules and {theorems} theorems"
  logInfo m!"Audited {checked} declarations in {modules.size} modules including {theorems} theorems."
  logInfo m!"Transitive axioms: {seen.toArray.qsort Name.lt}"

#print axioms GHS25.Selector.Budget.Prefix.weighted
#print axioms GHS25.Selector.Cache.Logical.readout
#print axioms Frodo.Security.GHSFrodo.onePass_of_counted
#print axioms Frodo.Security.GHSFrodo.onePass_of_two_traversals
#print axioms Frodo.Security.GHS5.theorem5_selection_user
#print axioms GHS25.Selector.Shift.Frodo.Reference.selected
#print axioms GHS25.Selector.SeedPrefix.selectedRate_bound
#print axioms Frodo.Security.GHSFrodo.seeded_selector_bound
#print axioms Frodo.Security.GHSFrodo.seeded_frodo_selector
#print axioms Frodo.Security.GHS.ClassicalExplicit.passive_budget
#print axioms Frodo.Security.GHS.ClassicalExplicit.passive_eq
#print axioms Frodo.Security.GHS.ClassicalExplicit.to_passive
#print axioms Frodo.Security.GHS.ClassicalExplicit.to_indCPA
#print axioms Frodo.Security.GHS.ClassicalExplicit.selectionError_le_worst
#print axioms Frodo.Security.GHSFrodo.explicit_fresh_selector
#print axioms Frodo.Security.GHS.Theorem8.direct_selected
#print axioms Frodo.Security.GHSFrodo.classical_fresh_selector
#print axioms Frodo.Security.GHSFrodo.classical_seeded_selector
#print axioms GHS25.Selector.ClassicalAccess.plant_le
#print axioms GHS25.Selector.ClassicalAccess.reads_bound
#print axioms GHS25.Selector.ClassicalAccess.transfer
#print axioms Frodo.Security.GHS.Theorem8.selector_procedure
#print axioms Frodo.Security.GHSFrodo.classical_counted_xof
#print axioms Frodo.Security.GHSFrodo.PublicFailure.frodo_secure
#print axioms Frodo.Security.GHSFrodo.PublicFailure.selected_of_secure
#print axioms Frodo.Security.GHSFrodo.PublicFailure.joint_message
#print axioms FilterBias.bias_eq
#print axioms FilterBias.filter_bound
#print axioms FilterBias.Binary.optimal
#print axioms FilterBias.Binary.sharp
#print axioms Price.selector_price
