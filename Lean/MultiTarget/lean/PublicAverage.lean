import Selector.Column
import Selector.Seed
import Selector.Search

/-! A public setup can affect both CPA procedures and the selected error.
Average the *signed* CPA differences first, with a separate bound for
each mode. The mode is chosen only after averaging. -/
namespace Frodo.Security.SeedOnly.Wire
open GHS25.Selector.Shift (Law)
open GHS25.Selector
noncomputable section

variable {X : Type} [Fintype X] (μ : Law X)

theorem publicAbsAvg (f : X → ℝ) : |μ.avg f| ≤ μ.avg (fun x => |f x|) := by
  unfold Law.avg
  simpa only [abs_mul,abs_of_nonneg (μ.nonneg _)] using
    Finset.abs_sum_le_sum_abs (fun x => μ.mass x * f x) Finset.univ

theorem publicAvgAdd (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := Seed.E_add μ f g

theorem publicAvgPrice (r : X → ℝ) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nn : ∀ x, 0 ≤ r x) (bound : μ.avg r ≤ δ) :
    μ.avg (fun x => (a * √(r x) + b)^2) ≤ (a * √δ + b)^2 := by
  have h := Search.weighted_mean μ.mass r (fun _ => 0) (fun x => a * √(r x) + b)
    μ.nonneg μ.total nn (fun _ => le_rfl) (fun x => by positivity)
    (τ:=0) bound (μ.avg_const 0).le ha hb (fun x => by simp)
  simpa only [Law.avg,Real.sqrt_zero,add_zero,mul_one] using h

theorem publicAvgMode (s e p : X → ℝ) {a g : ℝ} (ha : 0 ≤ a)
    (step : ∀ x, |s x| ≤ e x + (a * p x + g)) :
    |μ.avg s| ≤ μ.avg e + (a * |μ.avg p| + g) := by
  apply (publicAbsAvg μ s).trans
  apply (μ.avg_mono step).trans
  rw [publicAvgAdd,publicAvgAdd,← Law.mul_avg,Law.avg_const]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) ha) le_rfl)

theorem publicAvgBoth (s e p₁ p₂ : X → ℝ) {a b g₁ g₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ x, |s x| ≤ e x + min (a * p₁ x + g₁) (b * p₂ x + g₂)) :
    |μ.avg s| ≤ μ.avg e + min (a * |μ.avg p₁| + g₁) (b * |μ.avg p₂| + g₂) := by
  rw [add_min]
  exact le_min
    (publicAvgMode μ s e p₁ ha (fun x => (step x).trans (add_le_add le_rfl (min_le_left _ _))))
    (publicAvgMode μ s e p₂ hb (fun x => (step x).trans (add_le_add le_rfl (min_le_right _ _))))

end
end Frodo.Security.SeedOnly.Wire
