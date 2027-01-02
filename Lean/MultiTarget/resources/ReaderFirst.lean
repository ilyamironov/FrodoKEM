import ReaderWindow

/-! First-match selection in public order. The two nested unary sweeps
also cover a missing value or a value with several matching rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo.Security.Simulation.UniformCircuit Frodo.Security.Simulation.UniformCircuit.Routine
open Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d m : ℕ}

private theorem scan (v : Fin m → Bool) :
    (List.ofFn (fun i : Fin m =>
      if 0 < ((List.ofFn fun j => if v j then 1 else 0).take (i.val+1)).sum then 0 else 1)).sum =
        (List.finRange m).findIdx v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.findIdx_cons,List.findIdx_map,List.ofFn_succ,List.sum_cons]
    simp only [List.ofFn_succ (f:=fun j => if v j then 1 else 0),Fin.val_zero,Fin.val_succ,
      List.take_succ_cons,List.take_zero,List.sum_nil,List.sum_cons]
    cases e : v 0 with
    | true =>
      simp only [ite_true,show ∀ a : ℕ, 0 < 1+a by omega]
      simp [List.ofFn_const]
    | false =>
      simp only [Bool.false_eq_true,ite_false,Nat.zero_add,lt_self_iff_false]
      rw [Nat.add_comm 1]
      exact congrArg (·+1) (ih (v ∘ Fin.succ))

private theorem selected {α : Type} (p : α → Bool) (z : α) (xs : List α) :
    xs[xs.findIdx p]?.getD z = xs.foldr (fun j old => if p j then j else old) z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx_cons,List.foldr_cons]
    cases e : p x <;> simp [ih]

def firstHit (v : Fin m → Bool) [NeZero m] : Fin m :=
  (List.finRange m).foldr (fun j old => if v j then j else old) 0

theorem firstHit_eq (v : Fin m → Bool) [NeZero m] :
    index0 m ((List.finRange m).findIdx v) = firstHit v := by
  rw [firstHit,← selected]
  simp only [List.finRange,List.getElem?_ofFn,index0]
  split <;> rfl

def firstAt {u : ℕ → ℕ} [∀ n, NeZero (u n)] (size : Streaming.Box.Unary u)
    (v : ∀ n, X n → Fin (u n) → Bool)
    (test : Read input (d+2+2) (fun n x ctx => v n x (index0 (u n) (atReg 1 ctx)))) :
    Counter input d (fun n x _ => (firstHit (v n x)).val) :=
  let count : Counter input d (fun n _ _ => u n) :=
    (Counter.unary size 1).congr (fun _ _ _ _ => one_mul _)
  let idx := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let hit := test.counter (fun b => if b then 1 else 0)
  let hits := count.weaken.weaken.prefixSum hit (idx.add (Counter.const 1))
  let skip := (Read.lt (Counter.const 0) hits).chooseCounter (Counter.const 0) (Counter.const 1)
  (safe (count.sum skip) size).congr (by
    intro n x ctx _
    simp only [atReg,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      index0_val,decide_eq_true_eq]
    rw [scan,firstHit_eq])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
