import CoherentPass
import CoherentScore
import CoherentSource
import CoherentInit

/-! Pointwise agreement for the coherent monitor. This is a statement
about unitaries on a common register for fixed coins and a fixed table.
It does not package table-dependent operations as fixed circuit gates. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

def evaluate (ok : BitRecord.Select.Aligned cx) (mode : Public.Mode) : ℝ :=
  monitor (Q+Q) (fun A => chain (execute cx a j cap z coin T k ℓ ok A) (4*Q))
    (detect F₀ a j cap z coin T k) (marks F₀ p W U cap Q k)
    (prepared (boot F₀ p W Q k ℓ h₀ T) (blank F₀ p W Q k ℓ)) mode

theorem agrees (base : Ietf.Primitives) (mode : Public.Mode) :
    evaluate cx a j cap z coin T k ok mode =
      Control.Structural.score z.1.candidate (R).tree (R).height (Q+Q) (4*Q)
        (Branch.put (Stage.blank p) (emptyInit (EuclideanSpace.single (Source.blank p W false) 1)))
        mode Z := by
  exact monitor_eq (SparseDB.right SparseDB.weight) z.1.candidate (R).tree Z
    (source_fits a j cap z h₀ T base) (source_within a j cap z h₀ T)
    (BitSparse.valid a j cap z h₀ T) _ (inner_within p W)
    (register cx a j cap z coin T k ℓ)
    (fun A => chain (execute cx a j cap z coin T k ℓ ok A) (4*Q))
    (detect F₀ a j cap z coin T k) (marks F₀ p W U cap Q k)
    _ (start F₀ cx W Q k ℓ (R).fits h₀ T)
    (fun A ha => sweep cx ok a j cap z coin T k ℓ A ha)
    (fun idx => (detector F₀ cx a j cap z coin T k idx base).correct) mode

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
