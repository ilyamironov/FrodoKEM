import SelectLiveBoard
import TapeWitness

/-! The live-column contract quantified directly over the private tape. -/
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
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "h₀" => h
local notation "R" => Routed.Joint.programs a j (caps j) z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "load" => loaded a sz j z h₀ T
local notation "bits" => instruction a j z h₀ T
local notation "decode" => Pulse.Payload.decode (4*Q)
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- The exact right side of Machine.Body, restricted to select instructions. -/
def ExecutesSelect (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    ∀ (user : Fin (users j)) (ct : Source.Cipher p) (idx : ℕ),
    decode (bits A i x) = some (.select user ct,idx) →
    V (Loader.vector (load A i x)) =
      sumState (load A i) ((tick₀ A i).eval Z (EuclideanSpace.single x 1))

theorem contract {t : ℕ} (coin : Coins p t) (V : Unitary reg) :
    ExecutesSelect a sz j z (PrivateCoins.eval coin) T V ↔ Body a sz j z coin T V := Iff.rfl

/-- Interpolation is used only to close a universally quantified proof.
There is no interpolation in the program. -/
theorem all_tapes (V : Tape p → Unitary reg)
    (every : ∀ {t : ℕ} (coin : Coins p t), Body a sz j z coin T (V (PrivateCoins.eval coin))) :
    ExecutesSelect a sz j z h T (V h) := by
  obtain ⟨t,c,rfl,_⟩ := PrivateCoins.realizes_all h
  exact every c

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
