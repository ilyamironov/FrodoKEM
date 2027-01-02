import SelectLiveCore
import SelectWriteGates
import SynthWrite

/-! The controlled transposition on encoded records is the source save,
including zero-capacity histories and positions beyond the last row. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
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
local notation "cx" => BitRecord.Select.direct p
local notation "m₀" => Classical.arbitrary (Field p)
local notation "f" => BitRecord.selectionFormat m₀ w
local notation "bank" => BitRecord.history m₀ (2*q)
local notation "Z" => Physical.emptyEntry p w

private theorem forward {I Y : Type} [Fintype I] [Fintype Y] (wt : I → ℕ)
    (e : Y) (g : I → Y) (i : Fin d) (x : Control.Space I Y d) :
    (Coherent.Move.save wt e g i.val d).pull x = HistoryGate.savePerm e g d i x := by
  let M := (Coherent.Move.save wt e g i.val d).pull
  have a := SynthField.save_pull wt e g i (M x)
  have h := Machine.SelectLive.save_twice wt e g i.val d x
  change M (M x) = _ at h
  exact ((HistoryGate.savePerm e g d i).eq_symm_apply.mp (h.symm.trans a)).symm

theorem record_update (user : Fin u) (ct : Source.Cipher p) (r : ℕ)
    (x : Label p w (2*q)) :
    let o := some (Pulse.Code.select (w:=w) user ct,r)
    let result := BitRecord.selectedBits (Coherent.Synth.chosen coin T z o x)
    bank (Coherent.Synth.update w coin T z o x) =
      if h : r < 2*q then changeRow f ⟨r,h⟩ result (bank x) else bank x := by
  intro o result
  let g : Base p w → Entry p w := fun a =>
    Sum.inl (Sum.inr (Transport.select (Stage.context z (PrivateCoins.eval coin) T)
      user ct.1 ct.2 a.2))
  change bank ((Coherent.Move.save (SynthField.baseWeight p w) Z g r (2*q)).pull x) = _
  split
  · rename_i h
    let i : Fin (2*q) := ⟨r,h⟩
    rw [forward _ _ _ i]
    exact BitRecord.update_history m₀ i le_rfl x g f result (BitRecord.selection_exact _ _ _)
  · rename_i h
    rw [SynthField.save_off _ _ _ r (Nat.le_of_not_gt h)]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
