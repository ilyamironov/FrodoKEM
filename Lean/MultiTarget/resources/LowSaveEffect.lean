import SelectWriteEffect
import CoherentFields
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {w u c q t : ℕ} [NeZero u] [NeZero c] (z : Packet p u c)
    (coin : Coins p t) (T : Table p)
open private SelectWrite.forward from SelectWriteEffect

local notation "m₀" => Classical.arbitrary (Field p)
local notation "f" => BitRecord.replyFormat p w
local notation "bank" => BitRecord.history m₀ (2*q)
local notation "Z" => Physical.emptyEntry p w
local notation "vis" => Control.visible (Base p w) (Entry p w) (2*q)

def update (r : ℕ) (x : Label p w (2*q)) :=
  (Coherent.Move.save (SynthField.baseWeight p w) Z BitRecord.response r (2*q)).pull x

theorem visible (r : ℕ) (x : Label p w (2*q)) :
    vis (update r x) = vis x := by
  unfold update
  by_cases h : r < 2*q
  · let i : Fin (2*q) := ⟨r,h⟩
    rw [SelectWrite.forward _ _ _ i]
    exact HistoryGate.save_visible Z BitRecord.response _ i x
  rw [SynthField.save_off _ _ _ r (Nat.le_of_not_gt h)]

theorem record_update (r : ℕ) (x : Label p w (2*q)) :
    let result := BitRecord.replyBits m₀ (vis x).1
    bank (update r x) =
      if h : r < 2*q then SelectWrite.changeRow f ⟨r,h⟩ result (bank x) else bank x := by
  intro result
  unfold update
  split
  · rename_i h
    let i : Fin (2*q) := ⟨r,h⟩
    rw [SelectWrite.forward _ _ _ i]
    exact BitRecord.update_history m₀ i le_rfl x BitRecord.response f result (BitRecord.reply_exact _ _ _)
  · rename_i h
    rw [SynthField.save_off _ _ _ r (Nat.le_of_not_gt h)]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
