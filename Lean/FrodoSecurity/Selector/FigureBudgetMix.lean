import Selector.ClassicalRandom
import Selector.ClassicalRewards
import SecurityProofs.Shared.DeferredSampling
import Batteries.Tactic.OpenPrivate

/-! A mixture of bounded lookup trees can implement an expected number of
visits, divided by the public query cap. The simulation carries a cache.
Only on tables agreeing with its cache must the implementation be exact. -/
namespace Frodo.Security.Figure5Matching
open GHS25.Selector.ClassicalAccess DeferredSampling
open scoped Classical
noncomputable section
open private mix_subprob from Selector.ClassicalRandom
open private affine from Selector.ClassicalRewards

variable {I R V X : Type} {u b e g : ℕ}

theorem mean_mix [Fintype X] [Nonempty X]
    (f : X → (I ⊕ R → V) → Fin u → ℝ) (h : ∀ x, Mix b e (f x)) :
    Mix b e (fun T i => mean (fun x => f x T i)) := by
  let w := fun _ : X => (1 : ℝ) / Fintype.card X
  have mass : ∑ x, w x ≤ 1 := by
    simp only [w, ← Finset.sum_div]
    exact (mean_const (X := X) 1).le
  have pass := mix_subprob w (fun _ => by unfold w; positivity) mass f h
  simp only [w, one_div, ← Finset.mul_sum] at pass
  simpa only [mean, div_eq_inv_mul] using pass

/-- Multiplying the reported mass by the cap recovers the visit score.
This invariant covers the zero-cap case without dividing by zero. -/
def VisitsPlan (b e g : ℕ) (ok : (I ⊕ R → V) → Prop)
    (score : (I ⊕ R → V) → Fin u → ℝ) : Prop :=
  ∃ f, Mix b e f ∧ ∀ T, ok T → ∀ i, f T i * g = score T i

namespace VisitsPlan
variable {ok : (I ⊕ R → V) → Prop} {f : (I ⊕ R → V) → Fin u → ℝ}

theorem zero : VisitsPlan b e g ok (fun _ (_ : Fin u) => 0) :=
  ⟨_, Mix.zero, fun _ _ _ => zero_mul _⟩

theorem congr {ok' : (I ⊕ R → V) → Prop} {f' : (I ⊕ R → V) → Fin u → ℝ}
    (h : VisitsPlan b e g ok f) (sub : ∀ T, ok' T → ok T)
    (eq : ∀ T, ok' T → ∀ i, f T i = f' T i) :
    VisitsPlan b e g ok' f' := by
  obtain ⟨a,ha,ha'⟩ := h
  exact ⟨a,ha,fun T ht i => (ha' T (sub T ht) i).trans (eq T ht i)⟩

theorem finish (h : VisitsPlan b e g ok f) (good : ∀ T, ok T) :
    Mix b e (fun T i => f T i / g) := by
  by_cases hn : g = 0
  · simp only [hn,Nat.cast_zero,div_zero]
    exact Mix.zero
  obtain ⟨a,ha,eq⟩ := h
  have he : a = (fun T i => f T i / g) := by
    funext T i
    rw [← eq T (good T),mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact he ▸ ha

theorem draw [Fintype X] [Nonempty X] (f : X → (I ⊕ R → V) → Fin u → ℝ)
    (h : ∀ x, VisitsPlan b e g ok (f x)) :
    VisitsPlan b e g ok (fun T i => mean fun x => f x T i) := by
  unfold VisitsPlan at h
  choose a ha eq using h
  refine ⟨_, mean_mix a ha, ?_⟩
  intro T ht i
  simp only [mean, ← eq _ T ht i, div_mul_eq_mul_div, Finset.sum_mul]

theorem tagged [Fintype V] (x : I ⊕ R) (f : V → (I ⊕ R → V) → Fin u → ℝ)
    (h : ∀ v, VisitsPlan b e g ok (f v)) :
    VisitsPlan (b+1) e g ok (fun T => f (T x) T) := by
  unfold VisitsPlan at h
  choose a ha eq using h
  exact ⟨_, Mix.tagged x ha, fun T ht i => eq (T x) T ht i⟩

theorem localEnc [Fintype V] (r : R) (f : V → (I ⊕ R → V) → Fin u → ℝ)
    (h : ∀ v, VisitsPlan b e g (fun T => ok T ∧ T (.inr r) = v) (f v)) :
    VisitsPlan b (e+1) g ok (fun T => f (T (.inr r)) T) := by
  unfold VisitsPlan at h
  choose a ha eq using h
  exact ⟨_, Mix.localEnc r ha, fun T ht i => eq (T (.inr r)) T ⟨ht,rfl⟩ i⟩

theorem visit (j : Option (Fin u)) (h : VisitsPlan b e g ok f) :
    VisitsPlan b e (g+1) ok
      (fun T i => j.elim (0:ℝ) (fun a => if a = i then 1 else 0) + f T i) := by
  obtain ⟨a,ha,eq⟩ := h
  let s := fun i => j.elim (0:ℝ) (fun k => if k = i then 1 else 0)
  let d : ℝ := ↑(g+1 : ℕ)
  have hd : 0 < d := by unfold d; positivity
  have hs : ∀ i, 0 ≤ s i := by intro i; cases j <;> simp [s]; split <;> norm_num
  have tot : (∑ i, s i) ≤ 1 := by cases j <;> simp [s]
  have ht : (∑ i, s i / d) + g / d ≤ 1 := by
    rw [← Finset.sum_div, ← add_div, div_le_iff₀ hd, one_mul]
    unfold d
    push_cast
    exact (add_le_add tot le_rfl).trans_eq (add_comm _ _)
  refine ⟨_,affine ha le_rfl le_rfl _ _ (fun i => div_nonneg (hs i) hd.le)
    (div_nonneg (Nat.cast_nonneg _) hd.le) ht,?_⟩
  intro T hT i
  change (s i / d + a T i * (g / d)) * d = s i + _
  rw [add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', eq T hT i]

end VisitsPlan
end
end Frodo.Security.Figure5Matching
