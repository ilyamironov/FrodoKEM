import CoherentPayloadCost
import CoherentReplayRoute

/-! Selection on a target and two controls costs one three-input
conjunction and two Boolean gates per triple. -/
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


def routeSize (p : Profile) (w u c : ℕ) :=
  u*c*(latchWidth p*2+2) + ((w+1)*((w+1)*(w+1)))*3 + 20

theorem choose_size (f : Triple w → Bool) :
    (chooseAt (p:=p) (u:=u) (c:=c) (k:=k) f).size ≤ ((w+1)*((w+1)*(w+1)))*3 := by
  have eq : Fintype.card (Triple w) = (w+1)*((w+1)*(w+1)) := by
    simp only [Triple,Fintype.card_prod,Fintype.card_fin]
  rw [chooseAt,← eq]
  apply any_size (d:=2)
  intro y
  exact le_rfl

theorem watch_size (l : ℕ) (A : Pass) (j : Channel p w u b) (i : ℕ) :
    (watch (k:=k) (c:=c) l A j i).size ≤ ((w+1)*((w+1)*(w+1)))*3 + 4 := by
  cases i with
  | succ => exact Nat.zero_le _
  | zero =>
    have h := choose_size (p:=p) (u:=u) (c:=c) (k:=k)
      (fun y => signal l (Pulse.ordinary A (.observe y.1)) j)
    simp only [watch,Mux,found,either,const,Expr.size]
    omega

theorem regular_size (l : ℕ) (A : Pass) (j : Channel p w u b) (i : ℕ) (op : Opcode p) :
    (regular (k:=k) (c:=c) l A j i op).size ≤ ((w+1)*((w+1)*(w+1)))*3 :=
  choose_size _

theorem route_size (d : Public p u c) (l : ℕ) (A : Pass) (j : Channel p w u b)
    (i : ℕ) (op : Opcode p) :
    (routeBit (k:=k) d l A j i op).size ≤ routeSize p w u c := by
  have r := regular_size (k:=k) (c:=c) l A j i op
  have t := watch_size (k:=k) (c:=c) l A j i
  have req (a : Option (Cipher p)) := requestGate_size (k:=k) d a l A j i
  unfold routeSize routeBit
  split
  · simp only [Mux,const,Expr.size]; omega
  · rename_i ct
    have := req (some ct)
    simp only [Mux,const,Expr.size]; omega
  · have := req none
    simp only [Mux,const,Expr.size]; omega
  · simp only [Mux,const,Expr.size]; omega
  · simp only [Mux,const,Expr.size]; omega

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
