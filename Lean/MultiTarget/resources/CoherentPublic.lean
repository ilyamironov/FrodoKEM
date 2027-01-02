import CoherentLink

/-! Compare the monitor to the actual public test for every registered
matrix packet and every tape induced by the private coefficients. -/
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

def publicView (data : Wire.PublicData p u c) : GHS5.Slot u c → Rich p :=
  fun idx => (data.keys idx.1,T,(splitTape p h₀).1,data.fallback idx.1)

def auxiliary (data : Wire.PublicData p u c) : Shared.Coins p u c :=
  ((splitTape p h₀).2.1,(splitTape p h₀).2.2,data.pads)

theorem public_eq (base : Ietf.Primitives) (data : Wire.PublicData p U cap) (mode : Public.Mode) :
    evaluate cx a j cap (data,MatrixOracle.registered (ofBase p base) data.keys) coin T k ok mode =
    Hybrid.win (publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode) := by
  refine (agrees cx ok a j cap _ coin T k base mode).trans ?_
  have h := source_score a j cap base (publicView coin T data) data.salt
    (auxiliary coin data) data.body data.candidate mode
  have eq : (splitTape p).symm ((publicView coin T data (0,0)).2.2.1,
      (auxiliary coin data).1,(auxiliary coin data).2.1) = h₀ :=
    (splitTape p).symm_apply_apply h₀
  dsimp only at h
  rw [eq] at h
  exact h

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
