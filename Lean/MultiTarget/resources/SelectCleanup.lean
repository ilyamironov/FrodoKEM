import MonitorKernelBridge
import SynthScanApplied
import FreeScanPrice

/-! The compact select subroutine. The history update is a transposition,
including on occupied slots. The choice is recomputed after writing,
so the inverse traversal cleans every flag and both query buses. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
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
open Coherent Coherent.Synth
open Physical.HeaderGate (Along)
open AddressWire.Install (Moves)
open FreeDetect (Port clear)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

private theorem save_twice {I Y : Type} [Fintype I] [Fintype Y] (wt : I → ℕ)
    (z : Y) (f : I → Y) (r d : ℕ) (x : Control.Space I Y d) :
    (Move.save wt z f r d).pull ((Move.save wt z f r d).pull x) = x := by
  induction d generalizing r with
  | zero => rw [SynthField.save_off wt z f r (Nat.zero_le _),
      SynthField.save_off wt z f r (Nat.zero_le _)]
  | succ d ih =>
    cases r with
    | zero =>
      let t := f (Control.visible I Y d x.2)
      change (Equiv.swap z t (Equiv.swap z t x.1),x.2) = x
      rw [Equiv.swap_apply_self]
      rfl
    | succ r => exact Prod.ext rfl (ih r x.2)

variable [NeZero u] [NeZero c] (w : ℕ) (h : Tape p) (T : Table p) (z : Packet p u c)
local notation "V" => Stage.context z h T
local notation "G" => Prod.fst (Wire.splitTape p h)

/-- The selected payload is control data. Its time is a record index.
Every other opcode leaves the scan's data and history untouched. -/
def effect (o : Pulse.Output p w u) (x : Label p w d) : Label p w d :=
  match o with
  | some (.select i ct,j) => (Coherent.select V T G (Stage.blank p) w d i ct j).pull x
  | _ => x

theorem twice (o : Pulse.Output p w u) (x : Label p w d) :
    effect w h T z o (effect w h T z o x) = x := by
  rcases o with _ | ⟨op,j⟩
  · rfl
  cases op <;> try rfl
  exact save_twice _ _ _ _ _ _

theorem visible (o : Pulse.Output p w u) (x : Label p w d) :
    Control.visible _ _ d (effect w h T z o x) = Control.visible _ _ d x := by
  unfold effect
  split
  · exact Coherent.Synth.save_visible _ _ _ _ _ _
  · rfl

variable {t : ℕ} (coin : Coins p t)
theorem to_update (o : Pulse.Output p w u) (x : Label p w d) :
    effect w (PrivateCoins.eval coin) T z o x = Coherent.Synth.update w coin T z o x := by
  rcases o with _ | ⟨op,j⟩
  · rfl
  cases op <;> rfl

variable (cx : Address (Derive p) (addressWidth p)) (q k l : ℕ) (le : d ≤ 2*q)
  (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "S" => BitSparse.Packed.reserveSize p w q k
local notation "E" => Wide.Common.layout cx w q S l le
local notation "F" => Word (Pins.Code p w u q)
local notation "P" => Coherent.Synth.Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)
local notation "B" => 2*(q+q)+1

def clean (v : F) (x : Label p w d) : P := Coherent.Synth.place w q k l (v,(E).label x)

include ok in
theorem scan_moves (v : F) (x : Label p w d) (hx : Physical.cost p w d x ≤ B) :
    Moves ((scan cx w q k l le coin z hk).run T)
      (clean w cx q k l le v x)
      (clean w cx q k l le v (effect w (PrivateCoins.eval coin) T z (dec v) x)) := by
  intro ψ
  let y := effect w (PrivateCoins.eval coin) T z (dec v) x
  have hy : Physical.cost p w d y ≤ B := by
    unfold y
    rw [to_update,update_cost]
    exact hx
  have hit := scan_at cx w q k l le coin T z ok hk ψ v (fun _ => false) y hy
  rw [← to_update] at hit
  unfold y at hit
  rw [twice] at hit
  exact hit

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
