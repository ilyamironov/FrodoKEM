import DirectPrinter

/-! Select any enclosing counter without disturbing the stack or the
public input. The input head splits the unary size into the requested
index, one delimiter step, and the complementary (ascending) index. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}

namespace Seek

abbrev Mode (d : ℕ) := Fin d ⊕ (Bool ⊕ Unit)

variable (rev : Bool) (token : α)

def code : Code (Mode d) α
  | .inl k => fun _ b =>
    if k.val = 0 then
      if b = some true then ⟨some (.inl k),.right,.left,b,if rev then none else some token⟩
      else ⟨some (.inr (.inl false)),.right,.right,b,none⟩
    else
      let j : Fin d := ⟨k.val-1,by omega⟩
      ⟨some (.inl (if b = some true then k else j)),.stay,.left,b,none⟩
  | .inr (.inl false) => fun i b =>
    if i = some true then ⟨some (.inr (.inl false)),.right,.stay,b,if rev then some token else none⟩
    else ⟨some (.inr (.inl true)),.left,.stay,b,none⟩
  | .inr (.inl true) => returnLeft (.inr (.inl true)) (some (.inr (.inr ())))
  | .inr (.inr ()) => fun _ b =>
    if b.isSome then ⟨some (.inr (.inr ())),.stay,.right,b,none⟩
    else ⟨none,.stay,.left,b,none⟩

def encoded (q : List (Fin n)) := q.flatMap fun i => frame i.val []

theorem encoded_cons (q : List (Fin n)) (i : Fin n) :
    encoded (i :: q) = frame i.val (encoded q) := by
  simp [encoded,frame]

theorem store_eq (c : Ctx d n) (st : List Bool) : store c st = encoded (List.ofFn c) ++ st := by
  induction d with
  | zero => simp [store,encoded]
  | succ d ih =>
    rw [List.ofFn_succ,store,encoded_cons,ih]
    simp [frame]

theorem encoded_le (q : List (Fin n)) : (encoded q).length ≤ q.length * n := by
  induction q with
  | nil => simp [encoded]
  | cons i l ih =>
    rw [encoded_cons,frame,List.length_append,List.length_replicate,List.length_cons,
      List.length_cons,Nat.succ_mul]
    omega

theorem right (i : Tape) (st r : List Bool) :
    Run (code (d:=d) rev token) (some (.inr (.inr ()))) i (pos st r) none i
      (stack (r.reverse ++ st)) [] (r.length+1) := by
  induction r generalizing st with
  | nil => exact .step ⟨none,.stay,.left,none,none⟩ rfl .done
  | cons b r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .step ⟨some (.inr (.inr ())),.stay,.right,some b,none⟩ rfl (ih (b :: st))

theorem drop_frame (k : Fin d) (hk : k.val ≠ 0)
    (i : Tape) (m : ℕ) (st r : List Bool) :
    Run (code rev token) (some (.inl k)) i (back (frame m st) r)
      (some (.inl ⟨k.val-1,by omega⟩)) i
      (back st (false :: (List.replicate m true ++ r))) [] (m+1) := by
  induction m generalizing r with
  | zero =>
    refine .step ⟨some (.inl ⟨k.val-1,by omega⟩),.stay,.left,some false,none⟩ ?_ .done
    simp [code,hk,back,frame]
  | succ m ih =>
    rw [frame,List.replicate_succ,List.cons_append,
      show true :: List.replicate m true = List.replicate m true ++ [true] from
        (List.replicate_succ ..).symm.trans (List.replicate_succ' ..),List.append_assoc,
      List.singleton_append]
    refine .step ⟨some (.inl k),.stay,.left,some true,none⟩ ?_ (ih (true :: r))
    simp [code,hk,back]

theorem jump (k : Fin d) (i : Tape) (q : List (Fin n)) (eq : k.val = q.length) (st r : List Bool) :
    Run (code rev token) (some (.inl k)) i (back (encoded q ++ st) r)
      (some (.inl ⟨0,by omega⟩)) i (back st ((encoded q).reverse ++ r)) [] (encoded q).length := by
  induction q generalizing k r with
  | nil =>
    rcases k with ⟨k,h⟩
    change k = 0 at eq
    subst k
    exact .done
  | cons v q ih =>
    rw [List.length_cons] at eq
    have h := drop_frame rev token k (by omega) i v.val (encoded q ++ st) r
    have hh := h.trans (ih _ (by simp [eq]) _)
    rw [encoded_cons]
    simpa only [frame,List.append_assoc,List.cons_append,List.reverse_append,List.reverse_cons,
      List.reverse_replicate,List.singleton_append,List.length_append,List.length_cons,
      List.length_replicate, Nat.add_assoc,List.nil_append,Nat.add_comm 1] using hh

end Seek
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
