import Selector.ClassicalMix
import Selector.ClassicalPlan

/-!
# Normalizing the visit count in a classical lookup tree

A fresh visit awards one slot to at most one user. Increasing the number
of available slots dilutes all existing probabilities. Both operations can
be implemented at the leaves without making any further table queries.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical ENNReal
open Finset
noncomputable section

variable {I R V : Type} {u b e q b' e' q' : ℕ}

private theorem relabel (g : (Fin u → ℝ) → Fin u → ℝ)
    (valid : ∀ a, Seed.IsSelection a → Seed.IsSelection (g a))
    (t : Tree I R V (Fin u) b e) (hb : b ≤ b') (he : e ≤ e') :
    ∃ t' : Tree I R V (Fin u) b' e',
      ∀ T D, t'.choose T D = g (t.choose T D) := by
  induction t generalizing b' e' with
  | done a ha => exact ⟨.done (g a) (valid a ha), fun _ _ => rfl⟩
  | tagged x next ih =>
    cases b' with
    | zero => omega
    | succ b' =>
      choose t' eq using fun v => ih v (Nat.le_of_succ_le_succ hb) he
      refine ⟨.tagged x t', ?_⟩
      intro T D
      cases x with
      | inl i => exact eq (T i) T D
      | inr r => exact eq (D r) T D
  | localEnc r next ih =>
    cases e' with
    | zero => omega
    | succ e' =>
      choose t' eq using fun v => ih v hb (Nat.le_of_succ_le_succ he)
      exact ⟨.localEnc r t', fun T D => eq (D r) T D⟩

private theorem affine {f : (I ⊕ R → V) → Fin u → ℝ} (h : Mix b e f)
    (hb : b ≤ b') (he : e ≤ e')
    (r : Fin u → ℝ) (c : ℝ) (hr : ∀ i, 0 ≤ r i) (hc : 0 ≤ c)
    (total : (∑ i, r i) + c ≤ 1) :
    Mix b' e' (fun T i => r i + f T i * c) := by
  let g (a : Fin u → ℝ) (i : Fin u) := r i + a i * c
  have valid (a : Fin u → ℝ) (ha : Seed.IsSelection a) : Seed.IsSelection (g a) := by
    refine ⟨fun i => add_nonneg (hr i) (mul_nonneg (ha.nonneg i) hc), ?_⟩
    simp only [g, sum_add_distrib, ← sum_mul]
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left hc ha.total)) total
  obtain ⟨Ω, inst, μ, tree, eq⟩ := h
  choose new hnew using fun w => relabel g valid (tree w) hb he
  refine ⟨Ω, inst, μ, new, ?_⟩
  intro T i
  simp only [hnew, g, Seed.E_add, Seed.E_mul, Seed.E_const, eq]

/-- Normalizing by a new cap also works if the original cap was zero,
as that cap forces the original count to vanish. -/
private theorem normalize (a : ℝ≥0∞) (bound : a ≤ (q : ℝ≥0∞)) (q' : ℕ) :
    a.toReal / q * ((q : ℝ) / q') = a.toReal / q' := by
  by_cases h : q = 0
  · have ha : a = 0 := le_antisymm (by simpa [h] using bound) bot_le
    simp [ha]
  · rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

/-- An empty plan always abstains. -/
theorem Mix.zero : Mix b e (fun (_ : I ⊕ R → V) (_ : Fin u) => 0) := by
  have valid : Seed.IsSelection (fun _ : Fin u => 0) :=
    ⟨fun _ => le_rfl, by simp⟩
  refine ⟨Unit, inferInstance, Shift.Law.uniform Unit, fun _ => .done _ valid, ?_⟩
  intro T i
  exact Seed.E_const _ 0

/-- One uniformly chosen slot out of q+1 pays the current visit. -/
theorem Mix.visit (p : Fin u → Prop) (unique : ∀ i j, p i → p j → i = j)
    (f : (I ⊕ R → V) → Fin u → ℝ≥0∞) (fin : ∀ T i, f T i ≠ ⊤)
    (bound : ∀ T i, f T i ≤ (q : ℝ≥0∞))
    (h : Mix b e (fun T i => (f T i).toReal / q)) :
    Mix b e (fun T i => ((if p i then 1 else 0) + f T i).toReal / (↑(q+1 : ℕ) : ℝ)) := by
  let s (i : Fin u) : ℝ := if p i then 1 else 0
  have hs : ∑ i, s i ≤ 1 := by
    by_cases hp : ∃ i, p i
    · obtain ⟨i, hi⟩ := hp
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [s, hi]
      · intro j _ hji
        exact ite_eq_right (fun hj => hji (unique j i hj hi))
    · push Not at hp
      simp [s, hp]
  let d : ℝ := ↑(q+1 : ℕ)
  have hd : 0 < d := by unfold d; positivity
  have hr (i : Fin u) : 0 ≤ s i / d :=
    div_nonneg (by unfold s; split <;> norm_num) hd.le
  have hc : 0 ≤ (q : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hd.le
  have ht : (∑ i, s i / d) + q / d ≤ 1 := by
    rw [← sum_div, ← add_div, div_le_iff₀ hd, one_mul]
    unfold d
    push_cast
    exact (add_le_add hs le_rfl).trans_eq (add_comm _ _)
  have result := affine h le_rfl le_rfl _ _ hr hc ht
  refine Eq.mp (congrArg (Mix b e) ?_) result
  funext T i
  unfold d
  rw [normalize (f T i) (bound T i), ENNReal.toReal_add (by split <;> simp) (fin T i), add_div]
  by_cases hp : p i <;> simp [s, hp]

/-- Additional slots can be left unused. The path consumes no new calls. -/
theorem Mix.weaken (f : (I ⊕ R → V) → Fin u → ℝ≥0∞)
    (bound : ∀ T i, f T i ≤ (q : ℝ≥0∞))
    (h : Mix b e (fun T i => (f T i).toReal / q))
    (hb : b ≤ b') (he : e ≤ e') (hq : q ≤ q') :
    Mix b' e' (fun T i => (f T i).toReal / q') := by
  have hc : 0 ≤ (q : ℝ) / q' := by positivity
  have ht : (∑ _i : Fin u, (0 : ℝ)) + q / (q' : ℝ) ≤ 1 := by
    rw [sum_const_zero, zero_add]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hq) (Nat.cast_nonneg _)
  have result := affine h hb he _ _ (fun _ => le_rfl) hc ht
  refine Eq.mp (congrArg (Mix b' e') ?_) result
  funext T i
  exact (zero_add _).trans (normalize (f T i) (bound T i) _)

end
end GHS25.Selector.ClassicalAccess
