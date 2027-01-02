import ReaderRanked

/-! The detector's nested slot scan and the canonical product rank
visit slots in the same order, including zero-length arrays. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Source.Adaptive.Readout (Rank)
noncomputable section

private theorem product_get {A : Type} (c : ℕ) {u : ℕ}
    (f : Fin u → A) (i : Fin u) (j : Fin c) :
    ((List.ofFn f).flatMap (fun x => (List.finRange c).map (fun y => (x,y))))[j.val+c*i.val]? =
      some (f i,j) := by
  induction u with
  | zero => exact Fin.elim0 i
  | succ u ih =>
    rw [List.ofFn_succ,List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,mul_zero,add_zero,List.getElem?_append_left (by simp)]
      simp
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,← add_assoc,List.getElem?_append_right
        (by rw [List.length_map,List.length_finRange];omega),
        List.length_map,List.length_finRange,Nat.add_sub_cancel]
      exact ih (fun i => f i.succ) i

theorem slot_order (u c : ℕ) :
    ((List.finRange u).flatMap (fun x => (List.finRange c).map (fun y => (x,y)))) =
      Rank.ordered (Fin u × Fin c) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < Fintype.card (Fin u × Fin c)
  · let v := Rank.enum (Fin u × Fin c) ⟨i,h⟩
    have hi : i = Rank.position v := (Rank.position_enum (A:=Fin u × Fin c) ⟨i,h⟩).symm
    rw [hi,Rank.get_ordered_position]
    rcases v with ⟨x,y⟩
    rw [Rank.position_pair,Rank.position_fin,Rank.position_fin,Fintype.card_fin]
    exact product_get c (fun j => j) x y
  · have aux (l : List (Fin u)) :
        (l.flatMap fun i => (List.finRange c).map fun j => (i,j)).length = l.length*c := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,
          List.length_cons,Nat.succ_mul, Nat.add_comm]
    rw [List.getElem?_eq_none (by
      rw [aux,List.length_finRange]
      simpa only [Fintype.card_prod,Fintype.card_fin] using Nat.le_of_not_gt h),
      List.getElem?_eq_none (by rw [Rank.length_ordered];omega)]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard

namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula.Item
open Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout (Rank)
noncomputable section
variable {γ : Type} [Fintype γ] {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {d : ℕ} {zero : γ} {f : ∀ n, X n → List ℕ → ℕ} (g : Gates γ)

def vector (bound : Counter input d f) (body : Item input (d+2) zero) : Item input d zero :=
  ofScan (.vector g bound body.scan)

def both (a b : Item input d zero) : Item input d zero :=
  lut g (Read.const (fun x y _ => x && y)) a b (bit g (Read.const false))

def either (a b : Item input d zero) : Item input d zero :=
  lut g (Read.const (fun x y _ => x || y)) a b (bit g (Read.const false))

theorem vector_rank {A : Type} [Fintype A] [Rank A] (bound : Counter input d f)
    (body : Item input (d+2) zero) (n : ℕ) (x : X n) (r : List ℕ)
    (F : A → Plan γ) (size : f n x r = Fintype.card A)
    (eq : ∀ j, body.val n x ((Fintype.card A-1-Rank.position j)::Rank.position j::r) = F j) :
    (vector g bound body).val n x r =
      Formula.vector g (fun i => F (Rank.enum A i)) := by
  change Formula.vector g (rows (f n x r) (body.val n x) r) = _
  rw [size]
  congr 1
  funext i
  simpa only [rows,Rank.position_enum] using eq (Rank.enum A i)

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Formula.Item
