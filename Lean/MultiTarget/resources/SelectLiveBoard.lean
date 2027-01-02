import SelectCleanup
import SelectLive

/-! Link a clean scan operation on padded records to an actual live,
instruction-loaded column of the common hardware register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j))
open AddressWire.Install (Moves)
local notation "W" => widths j
local notation "U" => users j
local notation "Q" => a.uniform.time j
local notation "cx" => BitRecord.Select.direct p
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀
local notation "Z" => Physical.emptyEntry p W
local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "link₀" => Detector.link a sz j z
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ (d:=2*Q) le_rfl

section Actual
variable (h : Tape p) (T : Table p)
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "actual" => Label p W (Routed.Joint.Run.height R)

/-- Loading after occupation-preserving padding gives the same common
register as toggling the instruction word on the original source label. -/
theorem loaded_clean (A : Pass) (i : ℕ) (x : actual) :
    loaded a sz j z h T A i x =
      link₀ (cleanAt (instruction a j z h T A i x) (pad x)) := by
  rw [loaded_eq,SelectScan.clean,Coherent.Synth.padLayout cx W Q S ℓ (R).fits x]
  apply congrArg link₀
  simp only [Select.toggle,Detector.pinsSet,focus,Coherent.Synth.place,Coherent.Synth.cleared,
    Coherent.clean,Bool.false_xor]

/-- A select observed on a live reader visit has canonical wires and a
representable time. Arbitrary decoded words need not satisfy either fact. -/
theorem canonical (A : Pass) (i : ℕ) (x : actual)
    (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (user : Fin U) (ct : Source.Cipher p) (idx : ℕ)
    (hit : Pulse.Payload.decode (4*Q) (instruction a j z h T A i x) =
      some (.select user ct,idx)) :
    instruction a j z h T A i x = Pulse.Payload.encode (4*Q) (some (.select user ct,idx)) ∧
      idx ≤ 4*Q := by
  rw [instruction_eq a j z h T x A i ha hi,Pulse.Payload.tick _ _ _ _ _ _ hi.le] at hit
  constructor
  · rw [instruction_eq a j z h T x A i ha hi,hit]
  · exact Pulse.Payload.run_valid_at _ _ _ _ _ _ hi.le _ _ hit

end Actual

variable {t : ℕ} (coin : Coins p t) (T : Table p)
local notation "h₀" => PrivateCoins.eval coin
local notation "R" => Routed.Joint.programs a j (caps j) z h₀ T
local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "bits" => instruction a j z h₀ T
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "act₀" => Coherent.Synth.update W coin T z
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "padded" => Label p W (2*Q)
local notation "cost₀" => Physical.cost p W (2*Q)

theorem body_of_encoded_moves (V : Unitary reg)
    (proof : ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 →
      ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ), dec v = some (.select user ct,idx) →
      v = Pulse.Payload.encode (4*Q) (some (.select user ct,idx)) → idx ≤ 4*Q →
      Moves V (link₀ (cleanAt v x)) (link₀ (cleanAt v (act₀ (dec v) x)))) :
    Body a sz j z coin T V := by
  apply (direct_iff a sz j z coin T V).mp
  intro A ha i hi x hx user ct idx hit y hy same
  have price : cost₀ (pad x) ≤ 2*(Q+Q)+1 :=
    (Coherent.Synth.padCost (R).fits x).trans_le (BitSparse.occupancy (R).tree A i hx)
  obtain ⟨encoded,limit⟩ := canonical a j z h₀ T A i x ha hi user ct idx hit
  have step := proof (bits A i x) (pad x) price user ct idx hit encoded limit
  rw [hit,← hy] at step
  rw [loaded_clean a sz j z h₀ T A i x,loaded_clean a sz j z h₀ T A i y,same]
  exact step.column

theorem body_of_moves (V : Unitary reg)
    (proof : ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 →
      ∀ (user : Fin U) (ct : Source.Cipher p) (idx : ℕ), dec v = some (.select user ct,idx) →
      Moves V (link₀ (cleanAt v x)) (link₀ (cleanAt v (act₀ (dec v) x)))) :
    Body a sz j z coin T V :=
  body_of_encoded_moves a sz j z coin T V
    (fun v x hx user ct idx hit _ _ => proof v x hx user ct idx hit)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
