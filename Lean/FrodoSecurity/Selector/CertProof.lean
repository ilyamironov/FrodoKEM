import Selector.CertChecks

/-! A frequency certificate for the actual Frodo-640 coefficient law.
All probability, moment and rounding inequalities are theorems. The
separate hardness assumption enters only when a selector is applied. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Finset
open GHS25.Selector.Shift.Frodo (Certificate threshold)
set_option synthInstance.maxSize 10000

private def active : Finset (Fin grid) := univ.filter fun j => distFreq j < 10

private theorem active_iff (j : Fin grid) : j ∈ active ↔ distFreq j < 10 := by
  simp only [active, mem_filter, mem_univ, true_and]

/-- Full witness, including the five-point smoothing laws, for 2^32 users. -/
def certificate : Certificate χ ((2^32 : ℕ):ℝ) 2 grid where
  width := by decide
  symm := wordLaw_symm prof
  v := lift
  lift := lift_cast
  odd := lift_odd
  grid := by decide
  z := tilt
  tilt := by norm_num [tilt]
  active := active
  shifts j := smooth (distFreq j)
  α := 433
  U _ := (1052560385:ℝ)/scale
  norm j := (normNum (distFreq j):ℝ)/scale
  positive j _ := smooth_pos (distFreq j)
  order := by decide
  Upos _ _ := by unfold scale; positivity
  npos _ _ := by positivity
  root _ _ := prefactor
  moment j hj := moment_bound (distFreq j) _
    (Envelope.mark_nonneg χ.mass lift tilt (Envelope.root grid) j)
    (row (distFreq j)) (mark_at j) _
    (check_moment ⟨distFreq j, (active_iff j).mp hj⟩)

private def raw (j : Fin grid) : ℝ :=
  ∑ y, χ.mass y * Envelope.mark χ.mass lift tilt (Envelope.root grid) j y

def summand (U : ℝ) (n : ℕ → ℕ) (j : Fin grid) : ℝ :=
  let basic := ((2^32 : ℕ):ℝ) * raw j ^ 1280
  let sharp := U * ((n (distFreq j):ℝ)/scale)^1280
  Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j 1 *
    (if j ∈ active then min basic sharp else basic)

theorem small (U : ℝ) (n : ℕ → ℕ) (hu : 0 ≤ U) (j : Fin grid) (h : distFreq j < 10) :
    summand U n j ≤ ((row (distFreq j) 1:ℝ)/scale) *
      (U * ((n (distFreq j):ℝ)/scale)^1280) := by
  have nn : 0 ≤ Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j 1 :=
    norm_nonneg _
  dsimp only [summand]
  rw [ite_eq_left ((active_iff j).mpr h)]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) nn)
  exact mul_le_mul_of_nonneg_right (at_mag j 1 (by decide)) (by positivity)

theorem large (U : ℝ) (n : ℕ → ℕ) (j : Fin grid) (h : 10 ≤ distFreq j) :
    summand U n j ≤ (2:ℝ)*(2^32*((1036000000:ℝ)/scale)^1280) := by
  have hn : 0 ≤ raw j := sum_nonneg fun y _ =>
    mul_nonneg (χ.nonneg y) (Envelope.mark_nonneg _ _ _ _ _ _)
  have hj := mt (active_iff j).mp (not_lt.mpr h)
  dsimp only [summand]
  rw [ite_eq_right hj, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul (tail_one j h)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (tail_avg j h) 1280) (by positivity))
    (by positivity) (by norm_num)

/-- The exact IETF word law satisfies the three-decimal frequency bound.
No numerical or cryptographic hypothesis is needed. -/
theorem delta_margin : (certificate.estimate 640).delta + 1/2^162 ≤
    1/(2:ℝ)^(138.352:ℝ) := by
  refine le_trans (add_le_add (le_of_eq ?_) le_rfl) (aggregate (fun d => row d 1) normNum (summand ((1052560385:ℝ)/scale) normNum)
    (small _ _ (by unfold scale; positivity)) (large _ _) check_total)
  rw [Estimate.delta, Frequency.bound]
  apply congrArg ((64:ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [summand]
  rw [← mul_assoc (tilt ^ (-(4096:ℤ)) * (tilt+1) / ((grid:ℝ)*(tilt-1)))]
  rfl

theorem delta_le : (certificate.estimate 640).delta ≤ 1/(2:ℝ)^(138.352:ℝ) :=
  (le_add_of_nonneg_right (by positivity)).trans delta_margin

end
end Frodo.Security.Figure5Matching.Cert640
