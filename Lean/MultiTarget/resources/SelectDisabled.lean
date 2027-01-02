import SelectLiveBoard

/-! A select-only device fixes every live loaded input for which the
reader selects a different instruction or emits no instruction. -/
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
local notation "Z" => Physical.emptyEntry p W
local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "link₀" => Detector.link a sz j z
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q k₀ ℓ (d:=2*Q) le_rfl

local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "padded" => Label p W (2*Q)
local notation "cost₀" => Physical.cost p W (2*Q)
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)

private theorem inactive_bit {w u : ℕ} (n : ℕ) (o : Pulse.Output p w u)
    (miss : ∀ user ct idx, o ≠ some (.select user ct,idx)) :
    Pulse.Payload.encode n o (.inl 15) = false := by
  rcases o with _ | ⟨op,idx⟩
  · rfl
  cases op with
  | gate l => cases l <;> rfl
  | select user ct => exact (miss user ct idx rfl).elim
  | _ => rfl

section
variable (h : Tape p) (T : Table p)
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "bits" => instruction a j z h T
local notation "load" => loaded a sz j z h T
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- The guard only concerns decoded instructions. The inactive case includes
both valid non-select commands and the idle reader output. -/
def Off (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    (∀ user ct idx, dec (bits A i x) ≠ some (.select user ct,idx)) →
    V (Loader.vector (load A i x)) = Loader.vector (load A i x)

theorem off_of_moves_at (V : Unitary reg)
    (proof : ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 → v (.inl 15) = false →
      Moves V (link₀ (cleanAt v x)) (link₀ (cleanAt v x))) :
    Off a sz j z h T V := by
  intro A ha i hi x hx miss
  have price : cost₀ (pad x) ≤ 2*(Q+Q)+1 :=
    (Coherent.Synth.padCost (R).fits x).trans_le (BitSparse.occupancy (R).tree A i hx)
  have no : bits A i x (.inl 15) = false := by
    rw [instruction_eq a j z h T x A i ha hi] at miss ⊢
    apply inactive_bit
    intro user ct idx
    have bad := miss user ct idx
    rw [Pulse.Payload.tick _ _ _ _ _ _ hi.le] at bad
    exact bad
  rw [loaded_clean a sz j z h T A i x]
  exact (proof (bits A i x) (pad x) price no).column
end

theorem off_of_moves {t : ℕ} (coin : Coins p t) (T : Table p) (V : Unitary reg)
    (proof : ∀ (v : F) (x : padded), cost₀ x ≤ 2*(Q+Q)+1 → v (.inl 15) = false →
      Moves V (link₀ (cleanAt v x)) (link₀ (cleanAt v x))) :
    Off a sz j z (PrivateCoins.eval coin) T V :=
  off_of_moves_at a sz j z (PrivateCoins.eval coin) T V proof

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
