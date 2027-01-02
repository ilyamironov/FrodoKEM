import DirectPrinterSeek

/-! Counter lookup has a uniform linear upper bound for fixed loop
depth. Both orientations of a wire index are available to the printer. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800
variable {d n : ℕ} {α : Type}

namespace Seek

variable (rev : Bool) (token : α) (k : Fin d)

theorem lookup (hk : k.val = 0) (bs st : List Bool) (j : ℕ) (l r : List Bool) :
    Run (code rev token) (some (.inl k)) (pos l (List.replicate (j+1) true ++ bs))
      (back (frame j st) r) (some (.inr (.inl false)))
      (pos (List.replicate (j+1) true ++ l) bs)
      (pos (false :: st) (List.replicate j true ++ r))
      (if rev then [] else List.replicate j token) (j+1) := by
  induction j generalizing l r with
  | zero =>
    simp only [List.replicate_zero,ite_self]
    refine .step ⟨some (.inr (.inl false)),.right,.right,some false,none⟩ ?_ .done
    simp [code,hk,frame,back]
  | succ j ih =>
    have left : List.replicate (j+1+1) true ++ l = List.replicate (j+1) true ++ true :: l := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    have right : List.replicate (j+1) true ++ r = List.replicate j true ++ true :: r := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [left,right,frame,List.replicate_succ,List.cons_append,List.replicate_succ,List.cons_append]
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte,List.replicate_succ (n:=j) (a:=token)]
      refine .step ⟨some (.inl k),.right,.left,some true,some token⟩ ?_ (ih (true :: l) (true :: r))
      simp [code,hk,back]
    · simp only [↓reduceIte]
      refine .step ⟨some (.inl k),.right,.left,some true,none⟩ ?_ (ih (true :: l) (true :: r))
      simp [code,hk,back]

theorem remainder (bs : List Bool) (w : Tape) (j : ℕ) (l : List Bool) :
    Run (code (d:=d) rev token) (some (.inr (.inl false)))
      (pos l (List.replicate j true ++ false :: bs)) w (some (.inr (.inl true)))
      (back (List.replicate j true ++ l) (false :: bs)) w
      (if rev then List.replicate j token else []) (j+1) := by
  induction j generalizing l with
  | zero =>
    simp only [List.replicate_zero,ite_self]
    exact .step ⟨some (.inr (.inl true)),.left,.stay,w.head,none⟩ rfl .done
  | succ j ih =>
    rw [show List.replicate (j+1) true ++ l = List.replicate j true ++ true :: l by
       rw [List.replicate_succ',List.append_assoc,List.singleton_append],
       List.replicate_succ,List.cons_append]
    cases rev
    · exact .step ⟨some (.inr (.inl false)),.right,.stay,w.head,none⟩ rfl (ih (true :: l))
    · rw [List.replicate_succ]
      exact .step ⟨some (.inr (.inl false)),.right,.stay,w.head,some token⟩ rfl (ih (true :: l))

def before (c : Ctx d n) (j : Fin d) := encoded ((List.ofFn c).take j.val)

def time (n : ℕ) (c : Ctx d n) (j : Fin d) :=
  (before c j).length + ((c j).val+1) + ((c j).rev.val+1) + (n+1) +
    ((before c j).length + (c j).val + 1)

theorem time_le (c : Ctx d n) (j : Fin d) : time n c j ≤ 2*(d*n)+4*n+4 := by
  have h : (before c j).length ≤ d*n := by
    apply (encoded_le _).trans
    apply Nat.mul_le_mul_right
    simp
  unfold time
  omega

theorem correct (n : ℕ) (bs : List Bool) (c : Ctx d n) (st : List Bool) :
    Run (code rev token) (some (.inl k)) (home n bs) (stack (store c st)) none
      (home n bs) (stack (store c st))
      (List.replicate (if rev then (c k).rev.val else (c k).val) token) (time n c k) := by
  let q := (List.ofFn c).take k.val
  let s := encoded ((List.ofFn c).drop (k.val+1)) ++ st
  let i := c k
  let r := (encoded q).reverse
  let w := pos (false :: s) (List.replicate i.val true ++ r)
  have qi : q.length = k.val := by simp [q]
  have stack_eq : store c st = encoded q ++ frame i.val s := by
    have hi : k.val < (List.ofFn c).length := by simp
    have h := List.take_append_drop k.val (List.ofFn c)
    rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn] at h
    rw [store_eq,← h]
    simp only [encoded,List.flatMap_append,List.flatMap_cons,frame,List.append_assoc,
      List.cons_append,List.nil_append,q,i,s]
  have splitting : i.val+1 + i.rev.val = n := by rw [Fin.val_rev]; omega
  have a := jump rev token k (home n bs) q qi.symm (frame i.val s) []
  rw [List.append_nil] at a
  let z : Fin d := ⟨0,by omega⟩
  have b := lookup rev token z rfl (List.replicate i.rev.val true ++ false :: bs) s i.val [] r
  rw [List.append_nil,← List.append_assoc,← List.replicate_add,splitting] at b
  have t := remainder (d:=d) rev token bs w i.rev.val (List.replicate (i.val+1) true)
  rw [← List.replicate_add,Nat.add_comm i.rev.val,splitting] at t
  have e := rewind (code (d:=d) rev token) (.inr (.inl true)) (some (.inr (.inr ()))) rfl
    (List.replicate n true) (false :: bs) w
  rw [List.reverse_replicate,List.length_replicate] at e
  have f := right (d:=d) rev token (home n bs) (false :: s) (List.replicate i.val true ++ r)
  unfold r at f
  rw [List.reverse_append,List.reverse_reverse,List.reverse_replicate,List.append_assoc,
    List.length_append,List.length_reverse,List.length_replicate,Nat.add_comm i.val] at f
  have out := (((a.trans b).trans t).trans e).trans f
  rw [stack_eq]
  cases rev <;> simpa only [↓reduceIte,Bool.false_eq_true,List.nil_append,List.append_nil] using! out

def writer : Writer (fun n _ (c : Ctx d n) =>
    List.replicate (if rev then (c k).rev.val else (c k).val) token) where
  State := Mode d
  finite := inferInstance
  code := code rev token
  start := .inl k
  time n _ c := time n c k
  bound n _ := 2*(d*n)+4*n+4
  le _ _ c := time_le c k
  poly _ := (((Poly.const 2).mul ((Poly.const d).mul Poly.size)).add
    ((Poly.const 4).mul Poly.size)).add (Poly.const 4)
  correct := correct rev token k

end Seek
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Indexed
