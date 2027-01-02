import CoherentReplayRequest

/-! The opcode and payload wires of a permitted request are projections
plus at most one output gate. Testing denial compares public slot fields. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}


open Pulse.Payload (Pin)

theorem rawField_size (a : Option (Cipher p)) (pre : Bool) (l : ℕ) (j : Pin p w u b) :
    (rawField (k:=k) (c:=c) a pre l j).size = 0 := by
  rcases j with j|j|j|j|j|j|j|j <;> cases pre <;> cases a <;> rfl

theorem rawReply_size (j : Pin p w u b) :
    (rawReply (k:=k) (c:=c) j).size = 0 := by
  rcases j with j|j|j|j|j|j|j|j <;> rfl

theorem lift_size (f : Pin p w u b → Gate p w u c (k+1))
    (e : ∀ i, (f i).size = 0) (j : Channel p w u b) : (liftOut f j).size ≤ 1 := by
  cases j <;> simp [liftOut,Expr.size,e]

theorem accept_size (a : Option (Cipher p)) (l : ℕ) (A : Pass) (j : Channel p w u b) (i : ℕ) :
    (accept (k:=k) (c:=c) a l A j i).size ≤ 5 := by
  have h (pre : Bool) := lift_size (k:=k) (c:=c) _ (rawField_size a pre l) j
  have r := lift_size (k:=k) (c:=c) _ rawReply_size j
  have ht := h true
  have hf := h false
  match i with
  | 0 =>
    rw [accept]
    split <;> simp only [Mux,Expr.size,found,either,const] <;> omega
  | 1 =>
    rw [accept]
    split
    · simp only [Mux,tag,const,Expr.size]; omega
    · split <;> simp only [Mux,tag,const,Expr.size] <;> omega
  | 2 =>
    rw [accept]
    simp only [Mux,Expr.size,both,tag,found,either,const]
    omega
  | 3 =>
    rw [accept]
    split <;> simp only [Mux,Expr.size,both,tag,second,const] <;> omega
  | _+4 => exact Nat.zero_le _

theorem requestGate_size (d : Public p u c) (a : Option (Cipher p)) (l : ℕ) (A : Pass)
    (j : Channel p w u b) (i : ℕ) :
    (requestGate (k:=k) d a l A j i).size ≤ u*c*(latchWidth p*2+2)+12 := by
  have h := denied_size d (w:=w) (k:=k+1) a
  have t := accept_size (k:=k) (c:=c) a l A j i
  simp only [requestGate,Mux,const,Expr.size]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
