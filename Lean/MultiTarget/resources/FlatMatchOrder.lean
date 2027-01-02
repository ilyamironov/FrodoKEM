import ReaderExpr
import BitRecord

/-! One equality fold emits two leaf plans per bit in ascending order, a
    final true bit, then the combining tables in descending order. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (plan plan_size missing formulaGates)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Match

variable (p : Profile) {m b n : ℕ} (src : Fin m ⊕ Fin b → ℕ) (f : BitRecord.Format m b)
local notation "g" => formulaGates p

def test : Formula.Table := fun a c t => decide (a = c) && t

def position (k i : ℕ) := k + 2*i

def operands (idx : Fin n → Fin b) (pos : ℕ → ℕ) (s k : ℕ) (j : Fin n) :=
  (Formula.leaf g (src (.inr (idx j)))).run pos s (position k j.val) ++
    (plan p src (BitRecord.pick (f (idx j)))).run pos s (position k j.val + 1)

def combine (pos : ℕ → ℕ) (s k : ℕ) (j : Fin n) :=
  (Formula.table g pos (position k j.val) (position k j.val + 1)
    (k+3*n-(j.val+1)) s test).reverse

theorem order (idx : Fin n → Fin b) (pos : ℕ → ℕ) (s k : ℕ) :
    (plan p src (BitRecord.matchesWord f (List.ofFn idx))).run pos s k =
      (List.ofFn (operands p src f idx pos s k)).flatten ++
      (Formula.bit g true).run pos s (k+2*n) ++
      (List.ofFn (combine p (n:=n) pos s k)).flatten.reverse := by
  induction n generalizing k with
  | zero => simp [BitRecord.matchesWord,plan]
  | succ n ih =>
    let sub := fun j : Fin n => idx j.succ
    have offset (j : Fin n) : position k j.succ.val = position (k+2) j.val := by
      simp only [position,Fin.val_succ]
      omega
    have a : (fun j : Fin n => operands p src f idx pos s k j.succ) =
        operands p src f sub pos s (k+2) := by
      funext j
      rw [operands,offset]
      rfl
    have c : (fun j : Fin n => combine p pos s k j.succ) =
        combine p (n:=n) pos s (k+2) := by
      funext j
      rw [combine,combine,offset,Fin.val_succ]
      rw [show k+3*(n+1)-(j.val+1+1) = k+2+3*n-(j.val+1) by omega]
    have recStep := ih sub (k+2)
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,BitRecord.matchesWord,plan,plan,
      a,c,List.flatten_cons,List.flatten_cons,List.reverse_append]
    simp only [Formula.lut,Formula.root,Formula.leaf,plan_size,BitRecord.pick_size,
      Nat.mul_zero,Nat.add_zero,BitRecord.matches_size,List.length_ofFn]
    change _ ++ _ ++ (plan p src (BitRecord.matchesWord f (List.ofFn sub))).run pos s (k+2) ++ _ = _
    rw [recStep]
    simp only [operands,combine,Fin.val_zero,position,Nat.mul_zero,Nat.add_zero,
      List.reverse_reverse,show k+2+2*n = k+2*(n+1) by omega,
      show k+3*(n+1)-1 = k+2+3*n by omega,List.append_assoc]
    rfl

end Match

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
