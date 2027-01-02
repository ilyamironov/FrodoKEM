import PublicOpAcceptTag

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout
open Source (Position Cipher latchWidth replyWidth)
open Source.Adaptive.Readout.Packed (WireBit TagPin AddrPin Gate Mux payload)
open Source.Adaptive.Readout.Packed.Tick (rawField rawReply liftOut Channel)
open Source.Adaptive.Readout.Pulse.Payload (Pin)
open Source.Adaptive.Readout.Hardware (Device)
open Control.Structural (Pass)
open Formula (Item)
namespace Accept

/-! The four acceptance cases select a field write, a private query,
a reply save and a restore. Later times advance to the next phase.
All data controls are gates, including the tests of recorded tags. -/
open Reg (tickAt phaseAt recordAt carry)
variable {p : Profile} {w u b : ℕ}

def atTime (p : Profile) (w u b src j t : ℕ) (a : Option (Cipher p)) :=
  let h := tickAt b t
  let l := recordAt b t
  let f := phaseAt b t
  let bit := Formula.bit (formulaGates p)
  let off := bit false
  let tag2 := tag p w u src 0 2
  let row := lifted p w u b src j a
  if h < 1 then
    if f = b+2 then mux p (test p w u src 0) (row true false l) off else off
  else if h < 2 then
    mux p tag2 (if f = 1 then bit (mark b j 16 0)
      else if f = b+3 then row false false l else off) off
  else if h < 3 then
    mux p (conj p tag2 (test p w u src 1)) (bit (if f = b+3 then mark b j 18 (l+1) else false)) off
  else if h < 4 then
    if f = b+3 then mux p (conj p tag2 (tag p w u src 1 3)) (row false true l) off else off
  else bit (carry b j t 4 2 true)

theorem atTime_eq (c k src : ℕ) (a : Option (Cipher p)) (j : Channel p w u b) (t : Pulse.Time b) :
    atTime p w u b src (Rank.position j) (Rank.position t) a =
      plan p (Device.consecutive src) (Packed.Tick.accept (c:=c) (k:=k) a t.2.2.val
        (Pulse.phase t.1) j t.2.1.val) := by
  have ho : Formula.bit (formulaGates p) false = plan p (Device.consecutive src)
      (Packed.Tick.const (c:=c) (k:=k) t.2.2.val (.inl none) j) := by
    rw [Packed.Tick.const,off_eq]
    rfl
  simp only [atTime,Reg.tickAt_eq,Reg.recordAt_eq,Reg.phaseAt_eq,Reg.carry_eq]
  match t.2.1.val with
  | 0 =>
    rw [ite_eq_left (by decide : 0 < 1),Packed.Tick.accept]
    simp only [(phases t.1).1]
    rw [test_zero p w u c k src,lifted_eq c k src,ho]
    split <;> rfl
  | 1 =>
    rw [ite_eq_right (by decide : ¬1 < 1),ite_eq_left (by decide : 1 < 2),Packed.Tick.accept]
    simp only [(phases t.1).2.1,(phases t.1).2.2.1]
    rw [first_eq p w u c k src,lifted_eq c k src,pre_eq t.2.2.val j,ho]
    split_ifs <;> rfl
  | 2 =>
    rw [ite_eq_right (by decide : ¬2 < 1),ite_eq_right (by decide : ¬2 < 2),
      ite_eq_left (by decide : 2 < 3),Packed.Tick.accept]
    rw [first_eq p w u c k src,test_one p w u c k src,save_eq,ho]
    rfl
  | 3 =>
    rw [ite_eq_right (by decide : ¬3 < 1),ite_eq_right (by decide : ¬3 < 2),
      ite_eq_right (by decide : ¬3 < 3),ite_eq_left (by decide : 3 < 4),Packed.Tick.accept]
    simp only [(phases t.1).2.2.2]
    rw [first_eq p w u c k src,second_eq p w u c k src,lifted_eq c k src,ho]
    split <;> rfl
  | i+4 =>
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Nat.add_sub_cancel]
    rfl

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
