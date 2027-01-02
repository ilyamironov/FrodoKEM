import StreamOfFn

/-! The number of fully consumed rows identifies the row containing a
flat index. Empty rows are counted too, so an empty row can never be
mistaken for the owner of a live gate. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
noncomputable section
namespace Flat
variable {γ : Type} {k : ℕ}

def row (k : ℕ) (sizes : List ℕ) (i : ℕ) :=
  (List.ofFn (fun j : Fin k => if i < (sizes.take (j.val+1)).sum then 0 else 1)).sum

theorem row_head (m : ℕ) (sizes : List ℕ) (i : ℕ) (h : i < m) :
    row (k+1) (m::sizes) i = 0 := by
  have e (j : Fin (k+1)) :
      (if i < ((m::sizes).take (j.val+1)).sum then 0 else 1) = 0 := by
    rw [List.take_succ_cons,List.sum_cons,ite_eq_left (by omega)]
  simp only [row,e,List.ofFn_const,List.sum_replicate_nat,Nat.mul_zero]

theorem row_tail (m : ℕ) (sizes : List ℕ) (i : ℕ) (h : m ≤ i) :
    row (k+1) (m::sizes) i = row k sizes (i-m) + 1 := by
  have e (t : ℕ) : i < m+t ↔ i-m < t := by omega
  unfold row
  rw [List.ofFn_succ,List.sum_cons]
  rw [ite_eq_right (show ¬ i < ((m::sizes).take ((0 : Fin (k+1)).val+1)).sum by
    simpa using Nat.not_lt.mpr h),Nat.add_comm]
  simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,e]

theorem locate (xs : Fin k → List γ) (i : ℕ)
    (h : i < (List.ofFn xs).flatten.length) :
    let lens := List.ofFn (fun j => (xs j).length)
    ∃ j : Fin k, row k lens i = j.val ∧
      (List.ofFn xs).flatten[i]? = (xs j)[i - (lens.take j.val).sum]? := by
  induction k generalizing i with
  | zero => simp at h
  | succ k ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.length_append] at h
    let tail (j : Fin k) := xs j.succ
    let lens := List.ofFn (fun j => (tail j).length)
    by_cases e : i < (xs 0).length
    · refine ⟨0,?_,?_⟩
      · rw [List.ofFn_succ,row_head _ _ _ e]
        rfl
      · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_left e]
        simp
    · have le := Nat.le_of_not_lt e
      obtain ⟨j,q,t⟩ := ih tail (i-(xs 0).length) (by unfold tail;omega)
      refine ⟨j.succ,?_,?_⟩
      · rw [List.ofFn_succ,row_tail _ _ _ le,q]
        rfl
      · rw [List.ofFn_succ,List.flatten_cons,List.getElem?_append_right le,
          List.ofFn_succ,Fin.val_succ,List.take_succ_cons,List.sum_cons,← Nat.sub_sub]
        exact t

def rows (b : List ℕ → List γ) (ctx : List ℕ) (k : ℕ) (j : Fin k) :=
  b ((k-1-j.val)::j.val::ctx)

def sizes (b : List ℕ → ℕ) (ctx : List ℕ) (k : ℕ) :=
  List.ofFn (fun j : Fin k => b ((k-1-j.val)::j.val::ctx))

theorem at_index (b : List ℕ → List γ) (ctx : List ℕ) (k i : ℕ) (fallback : γ) :
    let lens := sizes (fun c => (b c).length) ctx k
    let j := row k lens i
    (if i < lens.sum then
       ((b ((k-1-j)::j::ctx))[i-(lens.take j).sum]?).getD fallback
     else fallback) =
      ((List.ofFn (rows b ctx k)).flatten[i]?).getD fallback := by
  let lens := sizes (fun c => (b c).length) ctx k
  have e : (List.ofFn (rows b ctx k)).flatten.length = lens.sum := by
    rw [List.length_flatten,List.map_ofFn]
    rfl
  by_cases h : i < lens.sum
  · obtain ⟨j,q,t⟩ := locate (rows b ctx k) i (e.symm ▸ h)
    change row k lens i = j.val at q
    unfold lens at h q
    simp only [ite_eq_left h,q,t]
    rfl
  · unfold lens at h e
    simp only [ite_eq_right h,List.getElem?_eq_none (show
      (List.ofFn (rows b ctx k)).flatten.length ≤ i by omega)]
    rfl

end Flat
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
