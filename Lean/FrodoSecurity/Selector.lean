import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Selector.Actual
import Selector.ActualFrodo
import Selector.Analysis
import Selector.Base
import Selector.Budget
import Selector.CCA
import Selector.Cache
import Selector.CacheUnitary
import Selector.Column
import Selector.Concrete
import Selector.Decode
import Selector.Envelope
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
import Selector.PublicLaw
import Selector.Response
import Selector.Sampler
import Selector.Scale
import Selector.Search
import Selector.Seed
import Selector.SeedPrefix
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
  unless modules.size == 45 && theorems > 0 do
    throwError "Incomplete selector inventory with {modules.size} modules and {theorems} theorems"
  logInfo m!"Audited {checked} declarations in {modules.size} modules including {theorems} theorems."
  logInfo m!"Transitive axioms: {seen.toArray.qsort Name.lt}"

#print axioms GHS25.Selector.Budget.Prefix.weighted
#print axioms GHS25.Selector.Cache.Logical.readout
#print axioms Frodo.Security.GHSFrodo.onePass_of_counted
#print axioms Frodo.Security.GHS5.theorem5_selection_user
#print axioms GHS25.Selector.Shift.Frodo.Reference.selected
#print axioms GHS25.Selector.SeedPrefix.selectedRate_bound
#print axioms Frodo.Security.GHSFrodo.seeded_selector_bound
#print axioms Frodo.Security.GHSFrodo.seeded_frodo_selector
