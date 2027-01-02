import CoherentTick
import CoherentSequence

/-! A full adaptive sweep, with the same source, packet, private
coefficients, table and sparse label at every tick. -/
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
    {t : ℕ} (coin : Coins p t) (T : Table p) (k l : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "S" => reserveSize p W Q k
local notation "L" => Wide.Common.layout cx W Q S l (Routed.Joint.Run.fits R)
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "bound" => 2*(Q+Q)

local notation "E" => register cx a j cap z coin T k l
local notation "step" => execute cx a j cap z coin T k l ok

theorem sweep (A : Pass) (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    chain (step A) (4*Q) ((E).pack v) =
      (E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  refine passes E (fun i => (tick (R).tree (R).height A i).eval Z) (step A)
    (live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A) (4*Q) ?_ v ?_
  · intro i hi x hx
    refine ⟨column cx ok a j cap z coin T k l A i ha hi x hx,?_⟩
    exact tick_live _ Z _ _ _ A i (BitSparse.valid a j cap z h₀ T) x hx
  · intro x hx
    rw [live]
    exact Nat.le_of_not_gt (fun h => hx (hv x h))

theorem uncompute (A : Pass) (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    (chain (step A) (4*Q)).symm ((E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v)) =
      (E).pack v := by
  rw [← sweep cx ok a j cap z coin T k l A ha v hv,LinearIsometryEquiv.symm_apply_apply]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
