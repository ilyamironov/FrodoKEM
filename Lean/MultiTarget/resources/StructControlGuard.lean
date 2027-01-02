import StructControlTape

/-! A guarded block and a coherent multiplexer over a one-hot address.
Nested uses add two wires per level, independent of the list length. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}


def blank (x : Core H n) := tag false false x

theorem blank_inj : Function.Injective (blank (H:=H) (n:=n)) := by
  intro x y h
  simp only [blank,tag,Suffix.append,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Prod.ext h.1 h.2.1

theorem invert_enable (x : Core H n) (e t : Bool) :
    invert (en n) (tag e t x) = tag (!e) t x := by
  refine Prod.ext rfl ?_
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    change Local.flip _ _ (atBit i) = (tag (!e) t x).2 (atBit i)
    simp [Local.flip]
  · intro b
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl|rfl
    · change Local.flip _ _ (en n) = (tag (!e) t x).2 (en n)
      simp [Local.flip]
    · change Local.flip _ _ (tmp n) = (tag (!e) t x).2 (tmp n)
      simp [Local.flip,Function.update_of_ne (en_tmp (n:=n)).symm]

def copyFlag (c : Fin n) : Local H (n+2) := .cx (atBit c) (en n)
def guarded (c : Fin n) (gs : List (Local H n)) :=
  [copyFlag c] ++ compileAll gs ++ [copyFlag c]

def sweep (c : Fin k → Fin n) (gs : Fin k → List (Local H n)) :=
  (List.finRange k).flatMap fun j => guarded (c j) (gs j)

theorem len_guarded (c : Fin n) (gs : List (Local H n)) :
    (guarded c gs).length ≤ 15*gs.length+2 := by
  have := compileAll_len gs
  simp only [guarded,List.length_append,List.length_cons,List.length_nil]
  omega

theorem len_sweep (c : Fin k → Fin n) (gs : Fin k → List (Local H n)) {b : ℕ}
    (h : ∀ i, (gs i).length ≤ b) : (sweep c gs).length ≤ k * (15*b+2) := by
  have aux (l : List (Fin k)) :
      (l.flatMap fun i => guarded (c i) (gs i)).length ≤ l.length * (15*b+2) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := len_guarded (c i) (gs i)
      have := h i
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  simpa only [sweep,List.length_finRange] using aux (List.finRange k)

variable [Fintype H] [Fintype I]
theorem copyFlag_apply (c : Fin n) (x : Core H n) (b : Bool) (v : State (Core H (n+2))) :
    (copyFlag c).run v (tag b false x) = v (tag (b ^^ x.2 c) false x) := by
  rw [copyFlag,cx _ _ (by simp),source]
  cases h : x.2 c <;> simp [invert_enable]

theorem guarded_ok {e : I → Core H n} {U : Unitary I} {gs : List (Local H n)}
    (a : Along e U (chain gs)) {c : Fin n} {b : Bool} (h : ∀ x, (e x).2 c = b) :
    Along (blank ∘ e) (if b then U else LinearIsometryEquiv.refl ℂ _)
      (chain (guarded c gs)) := by
  have lifted : Along (tag b false ∘ e) (if b then U else LinearIsometryEquiv.refl ℂ _)
      (chain (compileAll gs)) := by
    cases b
    · exact nest (f:=e) (U:=LinearIsometryEquiv.refl ℂ _) (fun _ _ h => h) (all_ok false gs)
    · exact nest a (all_ok true gs)
  intro s t eq x
  rw [guarded,chain_cat,chain_cat]
  change (copyFlag c).run (chain (compileAll gs) ((copyFlag c).run t)) (tag false false (e x)) = _
  rw [copyFlag_apply,h,Bool.false_xor]
  refine lifted s _ ?_ x
  intro y
  rw [Function.comp_apply,copyFlag_apply,h,Bool.xor_self]
  exact eq y

theorem sweep_ok {e : I → Core H n} {U : Fin k → Unitary I} {gs : Fin k → List (Local H n)}
    (a : ∀ i, Along e (U i) (chain (gs i))) {c : Fin k → Fin n} {j : Fin k}
    (h : ∀ i x, (e x).2 (c i) = decide (i = j)) :
    Along (blank ∘ e) (U j) (chain (sweep c gs)) := by
  have aux (l : List (Fin k)) (hl : l.Nodup) :
      Along (blank ∘ e) (if j ∈ l then U j else LinearIsometryEquiv.refl ℂ _)
        (chain (l.flatMap fun i => guarded (c i) (gs i))) := by
    induction l with
    | nil => exact fun _ _ h => h
    | cons i l ih =>
      obtain ⟨hne,hd⟩ := List.nodup_cons.mp hl
      have z := (guarded_ok (a i) (h i)).then_gate (ih hd)
      rw [List.flatMap_cons,chain_cat]
      by_cases eq : i = j
      · subst i
        simp only [decide_true,ite_true,ite_eq_right hne] at z
        rw [ite_eq_left (by simp)]
        exact z
      · simp only [decide_eq_false eq,Bool.false_eq_true,ite_false] at z
        simp only [List.mem_cons,Ne.symm eq,false_or]
        exact z
  simpa only [sweep,List.mem_finRange,ite_true] using aux (List.finRange k) (List.nodup_finRange k)

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
