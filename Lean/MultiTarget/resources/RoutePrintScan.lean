import RoutePrintLoop
import Mathlib.Data.Fintype.Prod

/-! A packet scan is a finite transducer, with a fixed per-bit emission
budget. Short outputs use silent transitions. The scan stops on blank and
returns to the first size bit, so scans can occur inside nested loops. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine
noncomputable section
variable {α S : Type}

structure Scan (S α : Type) where
  start : S
  update : S → Bool → S
  emit : S → Bool → List α
  width : ℕ
  fit : ∀ s b, (emit s b).length ≤ width

namespace Scan
variable (p : Scan S α)

def words : S → List Bool → List α
  | _, [] => []
  | s, b :: bs => p.emit s b ++ words (p.update s b) bs

abbrev State := Bool ⊕ (S × Fin (p.width+1))

def code : Code p.State α
  | .inl true => returnLeft (.inl true) none
  | .inl false => fun i w =>
    if i = some true then ⟨some (.inl false),.right,.stay,w,none⟩
    else ⟨some (.inr (p.start,0)),.right,.stay,w,none⟩
  | .inr (s,j) => fun i w =>
    match i with
    | none => ⟨some (.inl true),.left,.stay,w,none⟩
    | some b => if h : j.val < p.width then
      ⟨some (.inr (s,⟨j.val+1,Nat.succ_lt_succ h⟩)),.stay,.stay,w,(p.emit s b)[j.val]?⟩
      else ⟨some (.inr (p.update s b,0)),.right,.stay,w,none⟩

theorem skipSize (bs : List Bool) (w : Tape) (n : ℕ) (l : List Bool) :
    Run p.code (some (.inl false)) (pos l (List.replicate n true ++ false :: bs)) w
      (some (.inr (p.start,0))) (pos (false :: (List.replicate n true ++ l)) bs) w [] (n+1) := by
  induction n generalizing l with
  | zero => exact .step ⟨some (.inr (p.start,0)),.right,.stay,w.head,none⟩ rfl .done
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    rw [show true :: List.replicate n true = List.replicate n true ++ [true] from
      (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)]
    rw [List.append_assoc,List.singleton_append]
    exact .step ⟨some (.inl false),.right,.stay,w.head,none⟩ rfl (ih (true :: l))

theorem bit (s : S) (b : Bool) (bs l : List Bool) (w : Tape) (k j : ℕ) (eq : j+k = p.width) :
    Run p.code (some (.inr (s,⟨j,by omega⟩))) (pos l (b :: bs)) w
      (some (.inr (p.update s b,0))) (pos (b :: l) bs) w ((p.emit s b).drop j) (k+1) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    rw [List.drop_eq_nil_of_le (p.fit s b)]
    refine .step ⟨some (.inr (p.update s b,0)),.right,.stay,w.head,none⟩ ?_ .done
    simp [code,pos]
  | succ k ih =>
    have lt : j < p.width := by omega
    rw [List.drop_eq_getElem?_toList_append]
    refine .step ⟨some (Sum.inr (s,⟨j+1,Nat.succ_lt_succ lt⟩) : p.State),.stay,.stay,w.head,
      (p.emit s b)[j]?⟩ ?_ (ih (j+1) (by omega))
    simp [code,pos,lt]

theorem payload (s : S) (bs l : List Bool) (w : Tape) :
    Run p.code (some (.inr (s,0))) (pos l bs) w (some (.inl true))
      (back (bs.reverse ++ l) []) w (p.words s bs) (bs.length*(p.width+1)+1) := by
  induction bs generalizing s l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .step ⟨some (.inl true),.left,.stay,w.head,none⟩ rfl .done
  | cons b bs ih =>
    have h := p.bit s b bs l w p.width 0 (Nat.zero_add _)
    rw [List.drop_zero] at h
    rw [words,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm (bs.length * _),Nat.add_assoc]
    exact h.trans (ih _ _)

def generate [Fintype S] : Gen (fun _ bs => p.words p.start bs) where
  State := p.State
  finite := inferInstance
  code := p.code
  start := .inl false
  cost n k := (n+1) + (k*(p.width+1)+1) + ((k+(n+1))+1)
  poly h := by
    have inc := Poly.size.add (Poly.const 1)
    exact (inc.add ((h.mul (Poly.const _)).add (Poly.const 1))).add
      ((h.add inc).add (Poly.const 1))
  correct n bs st := by
    have first := p.skipSize bs (stack st) n []
    rw [List.append_nil] at first
    have mid := p.payload p.start bs (false :: List.replicate n true) (stack st)
    have last := rewind p.code (.inl true) none rfl
      (bs.reverse ++ false :: List.replicate n true) [] (stack st)
    rw [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.reverse_replicate,
      List.append_nil,List.append_assoc,List.singleton_append,List.length_append,List.length_reverse,
      List.length_cons,List.length_replicate] at last
    have h := (first.trans mid).trans last
    rw [List.nil_append,List.append_nil] at h
    exact h

end Scan

def Gen.flatMap (f : Bool → List α) : Gen (fun _ bs => bs.flatMap f) :=
  let p : Scan Unit α := ⟨(),fun _ _ => (),fun _ => f,(f false).length+(f true).length,
    by intro _ b; cases b <;> omega⟩
  p.generate.congr (by
    intro _ bs
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [Scan.words,List.flatMap_cons]; exact congrArg (f b ++ ·) ih)
end
end Frodo.Security.Simulation.UniformCircuit.Routine
