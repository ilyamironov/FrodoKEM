import DirectPrinter

/-! The descending loop consumes one stack bit before each call of the
body. The rest of the frame gives the exact index, even for nested loops.
The initial code has constant size independently of the number of calls. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}

open Gen

def downs (n m : ℕ) (h : m ≤ n) : List (Fin n) := List.ofFn (fun i : Fin m => Fin.castLE h i.rev)

theorem downs_succ {m : ℕ} (h : m+1 ≤ n) :
    downs n (m+1) h = ⟨m,h⟩ :: downs n m (by omega) := by
  unfold downs
  rw [List.ofFn_succ]
  simp only [Fin.rev_zero,Fin.rev_succ]
  rfl

theorem downs_all : downs n n le_rfl = List.ofFn (fun i : Fin n => i.rev) := by
  unfold downs
  congr

namespace Writer
variable {x : Output (d+1) α} (a : Writer x)

def repeatCode : Code (Loop ⊕ a.State) α
  | .inr z => a.code.lift Sum.inr (some (.inl .next)) z
  | .inl .openStack => fun _ b => ⟨some (.inl .mark),.stay,.right,b,none⟩
  | .inl .mark => fun _ _ => ⟨some (.inl .scan),.stay,.right,some false,none⟩
  | .inl .scan => fun i _ =>
    if i = some true then ⟨some (.inl .scan),.right,.right,some true,none⟩
    else ⟨some (.inl .rewind),.left,.left,none,none⟩
  | .inl .rewind => returnLeft (.inl .rewind) (some (.inl .next))
  | .inl .next => fun _ b =>
    if b = some true then ⟨some (.inr a.start),.stay,.left,none,none⟩
    else ⟨none,.stay,.left,none,none⟩

theorem scan (bs : List Bool) (n : ℕ) (l st : List Bool) :
    Run (repeatCode a) (some (.inl .scan)) (pos l (List.replicate n true ++ false :: bs))
      (more st) (some (.inl .rewind)) (back (List.replicate n true ++ l) (false :: bs))
      (stack (List.replicate n true ++ st)) [] (n+1) := by
  induction n generalizing l st with
  | zero => exact .step ⟨some (.inl .rewind),.left,.left,none,none⟩ rfl .done
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    rw [show true :: List.replicate n true = List.replicate n true ++ [true] from
      (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)]
    rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
    exact .step ⟨some (.inl .scan),.right,.right,some true,none⟩ rfl
      (ih (true :: l) (true :: st))

def copies (k : ℕ) (l : List α) := (List.replicate k l).flatten



def times (n k : ℕ) (c : Ctx d n) (l : List (Fin n)) :=
  (l.map (fun i => a.time n k (Fin.cons i c) + 1)).sum

theorem charge (n k : ℕ) (c : Ctx d n) (l : List (Fin n)) :
    a.times n k c l ≤ l.length * (a.bound n k+1) := by
  induction l with
  | nil => simp [times]
  | cons i l ih =>
    rw [times,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_right (a.le n k _) 1) ih

theorem iterate (n m : ℕ) (h : m ≤ n) (bs st : List Bool) (c : Ctx d n) :
    Run (repeatCode a) (some (.inl .next)) (home n bs)
      (stack (frame m (store c st))) none (home n bs) (stack (store c st))
      ((downs n m h).flatMap (fun i => x n bs (Fin.cons i c)))
      (a.times n bs.length c (downs n m h)+1) := by
  induction m with
  | zero =>
    simp only [downs,List.ofFn_zero,List.flatMap_nil,times,List.map_nil,List.sum_nil]
    exact .step ⟨none,.stay,.left,none,none⟩ rfl .done
  | succ m ih =>
    let i : Fin n := ⟨m,h⟩
    have b := (a.correct n bs (Fin.cons i c) st).lift
      (a.repeatCode) Sum.inr (some (.inl .next)) (fun _ => rfl)
    rw [store_cons] at b
    rw [downs_succ,List.flatMap_cons,times,List.map_cons,List.sum_cons]
    change Run _ _ _ _ _ _ _ _ (a.time n bs.length (Fin.cons i c) + 1 +
      a.times n bs.length c (downs n m _) + 1)
    rw [show a.time n bs.length (Fin.cons i c) + 1 + a.times n bs.length c (downs n m (by omega)) + 1 =
      a.time n bs.length (Fin.cons i c) + (a.times n bs.length c (downs n m (by omega)) + 1) + 1 by omega]
    rw [frame,List.replicate_succ,List.cons_append]
    exact .step ⟨some (Sum.inr a.start : Loop ⊕ a.State),.stay,.left,none,none⟩ rfl
      (b.trans (ih (by omega)))

def descending : Writer (fun n bs (c : Ctx d n) =>
    (List.ofFn (fun i : Fin n => i.rev)).flatMap fun i => x n bs (Fin.cons i c)) where
  State := Loop ⊕ a.State
  finite := by letI := a.finite; exact inferInstance
  start := .inl .openStack
  code := repeatCode a
  time n k c := (n+1 + (n+1)) + (a.times n k c (downs n n le_rfl)+1) + 1 + 1
  bound n k := (n+1 + (n+1)) + (n*(a.bound n k+1)+1) + 1 + 1
  le n k c := by
    have b := a.charge n k c (downs n n le_rfl)
    rw [show (downs n n le_rfl).length = n from List.length_ofFn] at b
    omega
  poly h := by
    have one := Poly.const 1
    have inc := Poly.size.add one
    exact ((((inc.add inc).add ((Poly.size.mul ((a.poly h).add one)).add one)).add one).add one)
  correct n bs c st := by
    have head := scan a bs n [] (false :: store c st)
    rw [List.append_nil] at head
    have tail := rewind (repeatCode a) (.inl .rewind) (some (.inl .next)) rfl
      (List.replicate n true) (false :: bs) (stack (List.replicate n true ++ false :: store c st))
    rw [List.reverse_replicate,List.length_replicate] at tail
    have h := (head.trans tail).trans (iterate a n n le_rfl bs st c)
    have eq : shift (stack (store c st)) .right = more (store c st) := by
      cases store c st <;> rfl
    rw [← downs_all]
    refine .step ⟨some (.inl .mark),.stay,.right,(stack (store c st)).head,none⟩ rfl ?_
    change Run _ _ _ (shift (stack (store c st)) .right) _ _ _ _ _
    rw [eq]
    exact .step ⟨some (.inl .scan),.stay,.right,some false,none⟩ rfl h

end Writer
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
