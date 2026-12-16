import Selector.Analysis
import Selector.ColumnTangent

/-! Price each frequency before combining the acceptance differences.
Where the unconditional bound is better, that frequency needs no test.
The remaining weights depend only on the certificate and the noise law. -/
noncomputable section
namespace GHS25.Selector
open Shift Finset
open scoped Classical
variable {X J : Type} [Fintype X] [Fintype J] [AddCommGroup X]
  {N : ℕ} {χ : Law X} {u : ℝ} {h : (Fin N → X) → ℝ}
  (F : Estimate J χ u h)

namespace Estimate

def directCost (j : J) : ℝ :=
  u * (∑ x, χ.mass x * F.mark j x) ^ N

def useShift (j : J) : Prop :=
  j ∈ F.active ∧ F.U j * F.norm j ^ N ≤ F.directCost j

def part (j : J) : ℝ :=
  F.coeff j * (if F.useShift j then F.U j * F.norm j ^ N else F.directCost j)

def slope (j : J) : ℝ :=
  if F.useShift j then F.part j * (((F.α:ℝ)-1)/F.α) else 0

def total : ℝ := ∑ j, F.part j

def mix (j : J) : ℝ := F.slope j / F.total

theorem delta_total [DecidableEq J] : F.delta = 64 * F.total := by
  unfold delta Frequency.bound total
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold part useShift directCost
  by_cases hj : j ∈ F.active
  · simp only [hj, true_and, ite_true]
    split
    · next h => rw [min_eq_right h]
    · next h => rw [min_eq_left (le_of_not_ge h)]
  · simp [hj]

theorem part_nn (hu : 0 < u) (j : J) : 0 ≤ F.part j := by
  apply mul_nonneg (F.cpos j)
  split
  · next hj => exact mul_nonneg (F.Upos j hj.1).le (pow_nonneg (F.npos j hj.1) _)
  · exact mul_nonneg hu.le (pow_nonneg (sum_nonneg fun x _ =>
      mul_nonneg (χ.nonneg x) (F.mpos j x)) _)

theorem slope_bounds (hu : 0 < u) (j : J) :
    0 ≤ F.slope j ∧ F.slope j ≤ F.part j := by
  have ha : 1 ≤ (F.α : ℝ) := Nat.one_le_cast.mpr F.order
  have hp := F.part_nn hu j
  unfold slope
  split
  · exact ⟨mul_nonneg hp (div_nonneg (sub_nonneg.mpr ha) (by positivity)),
      mul_le_of_le_one_right hp ((div_le_one (by positivity : (0:ℝ)<F.α)).mpr
        (sub_le_self _ zero_le_one))⟩
  · exact ⟨le_rfl, hp⟩

theorem total_nn (hu : 0 < u) : 0 ≤ F.total := sum_nonneg fun j _ => F.part_nn hu j

theorem mix_nn (hu : 0 < u) (j : J) : 0 ≤ F.mix j :=
  div_nonneg (F.slope_bounds hu j).1 (F.total_nn hu)

theorem mix_sum (hu : 0 < u) : ∑ j, F.mix j ≤ 1 := by
  unfold mix
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  rcases (F.total_nn hu).eq_or_lt with hz | hp
  · rw [← hz, div_zero]; exact zero_le_one
  exact (div_le_one hp).mpr (sum_le_sum fun j _ => (F.slope_bounds hu j).2)

theorem total_mix (hu : 0 < u) (j : J) : F.total * F.mix j = F.slope j := by
  unfold mix
  rcases (F.total_nn hu).eq_or_lt with hz | hp
  · have hj : F.slope j ≤ F.total := (F.slope_bounds hu j).2.trans
      (single_le_sum (fun k _ => F.part_nn hu k) (mem_univ j))
    rw [← hz, zero_mul]
    exact le_antisymm (F.slope_bounds hu j).1 (hj.trans_eq hz.symm)
  exact mul_div_cancel₀ _ hp.ne'

end Estimate
end GHS25.Selector
