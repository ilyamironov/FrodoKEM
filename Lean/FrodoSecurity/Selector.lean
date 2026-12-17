import Selector.Actual
import Selector.ActualFrodo
import Selector.Analysis
import Selector.Base
import Selector.Budget
import Selector.CCA
import Selector.Cache
import Selector.CacheUnitary
import Selector.CertAggregate
import Selector.CertCCA
import Selector.CertChecks
import Selector.CertCos
import Selector.CertLag
import Selector.CertLagData
import Selector.CertLagTable
import Selector.CertMagnitude
import Selector.CertMoment
import Selector.CertMomentData
import Selector.CertParams
import Selector.CertPrice
import Selector.CertProof
import Selector.CertRows
import Selector.CertSampler
import Selector.CertSquare
import Selector.CertSupport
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
import Selector.ColumnCCA
import Selector.ColumnContrast
import Selector.ColumnFresh
import Selector.ColumnGenerator
import Selector.ColumnJoint
import Selector.ColumnPMF
import Selector.ColumnPrice
import Selector.ColumnSeed
import Selector.ColumnSelection
import Selector.ColumnSum
import Selector.ColumnSupport
import Selector.ColumnTangent
import Selector.ColumnWeights
import Selector.Concrete
import Selector.Decode
import Selector.DuplicateAtom
import Selector.DuplicateCCA
import Selector.DuplicateCache
import Selector.DuplicateColumn
import Selector.DuplicateJoint
import Selector.DuplicateKeys
import Selector.DuplicateQuantum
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
import Selector.FigureBudget
import Selector.FigureBudgetMix
import Selector.FigureBuffers
import Selector.FigureCCA
import Selector.FigureCell
import Selector.FigureCellDefs
import Selector.FigureFresh
import Selector.FigureIdentity
import Selector.FigureJoint
import Selector.FigureJointCore
import Selector.FigureKeyLaw
import Selector.FigureKeyLawSlots
import Selector.FigureKeys
import Selector.FigureKeysDefs
import Selector.FigureNoise
import Selector.FigureNoiseBase
import Selector.FigurePrice
import Selector.FigureRate
import Selector.FigureScores
import Selector.FigureSeeded
import Selector.FigureSelection
import Selector.FigureTable
import Selector.FigureTransfer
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
import Selector.GaussianBins
import Selector.GaussianBinsCheck
import Selector.GaussianBinsData
import Selector.GaussianBinsMass
import Selector.GaussianBinsTaylor
import Selector.GaussianBudget
import Selector.GaussianCCA
import Selector.GaussianGenerator
import Selector.GaussianIdeal
import Selector.GaussianJoint
import Selector.GaussianLaw
import Selector.GaussianMix
import Selector.GaussianMoments
import Selector.GaussianMomentsData
import Selector.GaussianMomentsDefs
import Selector.GaussianMomentsFrodo
import Selector.GaussianNormal
import Selector.GaussianPrice
import Selector.GaussianProduct
import Selector.GaussianProductBase
import Selector.GaussianProfile
import Selector.GaussianRisk
import Selector.GaussianSeed
import Selector.GaussianSwitch
import Selector.GaussianSwitchSmall
import Selector.GaussianTest
import Selector.GaussianUniform
import Selector.GaussianWeight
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
import Selector.Quantum1344
import Selector.QuantumArithmetic
import Selector.QuantumJoint
import Selector.QuantumSmaller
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
import Selector.StatCCA
import Selector.StatMoment
import Selector.StatProof
import Selector.StatRisk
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
#print axioms Frodo.Security.GHS.Theorem8.selectorTest_legal
#print axioms Frodo.Security.GHS.Theorem8.direct_with_fee
#print axioms Frodo.Security.GHS.Theorem8.direct_average
#print axioms Frodo.Security.GHSFrodo.classical_xof_selector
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
#print axioms GHS25.Selector.Shift.Frodo.selected_joint_seeded_lwe
#print axioms Frodo.Security.Figure5Matching.weighted_selection
#print axioms Frodo.Security.Figure5Matching.cca_selector640
#print axioms Frodo.Security.Figure5Matching.cca_selector640_bits
#print axioms Frodo.Security.Figure5Matching.Cert640.delta_le
#print axioms Frodo.Security.Figure5Matching.sampler_wordLaw
#print axioms Frodo.Security.Figure5Matching.frequency640_le
#print axioms Frodo.Security.Figure5Matching.failure_charge640
#print axioms Frodo.Security.Figure5Matching.cca_selector640_certified
#print axioms GHS25.Selector.Shift.Frodo.selected_joint_unshifted
#print axioms GHS25.Selector.Shift.Frodo.selected_one_column
#print axioms Frodo.Security.Figure5Matching.Cert640.stat_delta
#print axioms Frodo.Security.Figure5Matching.statistical640
#print axioms Frodo.Security.Figure5Matching.cca_stat640
#print axioms Frodo.Security.Figure5Matching.seeded_support640
#print axioms Frodo.Security.Figure5Matching.wordPMF_ietf
#print axioms Frodo.Security.Figure5Matching.seedColumnGap_eq_colAdv
#print axioms Frodo.Security.Figure5Matching.weighted_column
#print axioms Frodo.Security.Figure5Matching.cca_column640
#print axioms Frodo.Security.Figure5Matching.cca_column640_bits
#print axioms Frodo.Security.Figure5Matching.mean_duplicate640_lt
#print axioms Frodo.Security.Gaussian.switch_bound
#print axioms Frodo.Security.Figure5Matching.mean_duplicate_tight
#print axioms Frodo.Security.Figure5Matching.cca_column640_tight_bits
#print axioms Frodo.Security.Figure5Matching.cca_gaussian640
#print axioms Frodo.Security.Figure5Matching.cca_gaussian640_best
#print axioms Frodo.Security.Figure5Matching.cca_gaussian640_ideal
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.source_cca_bound_by_pke
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.source_cca_bound_by_seeded_clock
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.source_cca_bound_1344_tight
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.multiGame_joint
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.source_cca_bound_640_tight
#print axioms Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry.source_cca_bound_976_tight
