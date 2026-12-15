import Selector.ClassicalMix
import Selector.ClassicalPlan

/-!
# Table-independent random choices in the classical selector

Use a disjoint union of the branches' coin spaces and assign any missing
probability mass to a leaf that abstains.
-/
namespace GHS25.Selector.ClassicalAccess
open scoped Classical ENNReal
open Frodo.Security.GHS.Theorem7.Selected
open Finset OracleComp
noncomputable section

variable {I R V X : Type} {u b e q : ℕ} [Fintype X]

private theorem mix_subprob (p : X → ℝ) (pos : ∀ x, 0 ≤ p x) (mass : ∑ x, p x ≤ 1)
    (g : X → (I ⊕ R → V) → Fin u → ℝ) (h : ∀ x, Mix b e (g x)) :
    Mix b e (fun T i => ∑ x, p x * g x T i) := by
  unfold Mix at h
  choose Ω inst μ path hp using h
  let : ∀ x, Fintype (Ω x) := inst
  let weights : Option (Σ x, Ω x) → ℝ
    | none => 1 - ∑ x, p x
    | some z => p z.1 * (μ z.1).mass z.2
  let ν : Seed.Law (Option (Σ x, Ω x)) :=
    { mass := weights
      nonneg := by
        intro z
        cases z with
        | none => exact sub_nonneg.mpr mass
        | some z => exact mul_nonneg (pos _) ((μ _).nonneg _)
      total := by
        rw [Fintype.sum_option, Fintype.sum_sigma]
        simp only [weights, ← mul_sum]
        refine Eq.trans (congrArg ((1 - ∑ x, p x) + ·) ?_) (sub_add_cancel _ _)
        apply sum_congr rfl
        intro x _
        exact (congrArg (p x * ·) (μ x).total).trans (mul_one _) }
  let tree : Option (Σ x, Ω x) → Tree I R V (Fin u) b e
    | none => .done (fun _ => 0) ⟨fun _ => le_rfl, by simp⟩
    | some z => path z.1 z.2
  refine ⟨_, inferInstance, ν, tree, ?_⟩
  intro T i
  rw [Seed.E, Fintype.sum_option, Fintype.sum_sigma]
  simp only [ν, weights, tree, Tree.choose, Tree.run, mul_zero, zero_add]
  apply sum_congr rfl
  intro x _
  rw [← hp x T i, Seed.E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The successor can use a different finite coin space at each outcome.
A failed random draw contributes no public visits. -/
theorem Mix.random (d : ProbComp X)
    (f : X → (I ⊕ R → V) → Fin u → ℝ≥0∞) (fin : ∀ x T i, f x T i ≠ ⊤)
    (h : ∀ x, Mix b e (fun T i => (f x T i).toReal / q)) :
    Mix b e (fun T i => (avg d (fun x => f x T) i).toReal / q) := by
  let p := fun x => (probOutput d x).toReal
  have total : ∑ x, p x ≤ 1 := by
    have hsum : ∑ x, probOutput d x ≤ 1 := by
      simpa only [tsum_fintype] using (show ∑' x, probOutput d x ≤ 1 from tsum_probOutput_le_one)
    rw [show p = (fun x => (probOutput d x).toReal) from rfl,
      ← ENNReal.toReal_sum (fun _ _ => probOutput_ne_top)]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hsum
  have eq (T : I ⊕ R → V) (i : Fin u) :
      (avg d (fun x => f x T) i).toReal / q = ∑ x, p x * ((f x T i).toReal / q) := by
    rw [avg, tsum_fintype, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top
      probOutput_ne_top (fin x T i)), sum_div]
    simp only [p, ENNReal.toReal_mul, mul_div_assoc]
  simp only [eq]
  exact mix_subprob p (fun _ => ENNReal.toReal_nonneg) total _ h

end
end GHS25.Selector.ClassicalAccess
