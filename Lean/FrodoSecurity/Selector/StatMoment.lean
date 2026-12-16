import Selector.CertProof

/-! A second-moment certificate for Frodo-640 with no smoothing.
The shift is always zero, so the selector's input law remains unchanged. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 10000

open Finset
open GHS25.Selector.Shift.Frodo (Certificate)
open private sumN sumN_cast from Selector.CertChecks
open private active active_iff from Selector.CertProof

/-- Rounded-up root mean squares of the ten inner frequency envelopes,
in units of 10⁻⁹. -/
def statNorm (d : ℕ) : ℕ :=
  [1075134799,1074712806,1073451665,1071365730,1068478412,
   1064821439,1060433880,1055360995,1049652964,1043363566][d]?.getD 0

private def squared (d : ℕ) : ℕ :=
  sumN (fun i => cnt (ix i).natAbs * row d (ix i).natAbs ^ 2) 25

private theorem squareChecks : ∀ d : Fin 10,
    squared d.val ≤ 65536 * statNorm d.val ^ 2 := by
  decide +kernel

private def noShift : Law X where
  mass x := if x = 0 then 1 else 0
  nonneg x := by split <;> norm_num
  total := by simp

private theorem unshifted : conv χ.mass noShift.mass = χ.mass := by
  funext a
  simp [conv, noShift, sub_eq_zero, mul_ite]

private theorem secondMoment (j : Fin grid) (hj : j ∈ active) :
    let ρ := conv χ.mass noShift.mass
    let m := Envelope.mark χ.mass lift tilt (Envelope.root grid) j
    ∑ a, ρ a * (χ.mass a * m a / ρ a) ^ 2 ≤ ((statNorm (distFreq j) : ℝ)/scale)^2 := by
  dsimp only
  rw [unshifted]
  have bound : (squared (distFreq j) : ℝ) ≤ 65536 * (statNorm (distFreq j) : ℝ)^2 := by
    exact_mod_cast squareChecks ⟨distFreq j, (active_iff j).mp hj⟩
  calc
    _ = ∑ a, χ.mass a * (Envelope.mark χ.mass lift tilt (Envelope.root grid) j a)^2 := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : χ.mass a = 0
      · simp [h]
      · rw [mul_div_cancel_left₀ _ h]
    _ ≤ (squared (distFreq j) : ℝ)/(65536*scale^2) := by
      rw [sum_support _ (by intro a ha; simp [ha]), squared, sumN_cast, sum_div]
      refine sum_le_sum fun i hi => ?_
      have m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Envelope.mark_nonneg _ _ _ _ _ _) (mark_at j i (mem_range.mp hi)) 2)
        (χ.nonneg (ix i))
      rw [mass_ix i (mem_range.mp hi)]
      rwa [mass_ix i (mem_range.mp hi), div_pow, div_mul_div_comm, ← Nat.cast_pow,
        ← Nat.cast_mul] at m
    _ ≤ _ := by
      rw [div_pow, div_le_div_iff₀ (by unfold scale; positivity) (by unfold scale; positivity)]
      linarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg (scale : ℝ))]

/-- For 2^32 users the second-moment inequality costs a factor of 2^16. -/
def statCertificate : Certificate χ ((2^32 : ℕ):ℝ) 2 grid where
  width := by decide
  symm := wordLaw_symm prof
  v := lift
  lift := lift_cast
  odd := lift_odd
  grid := by decide
  z := tilt
  tilt := by norm_num [tilt]
  active := active
  shifts _ := noShift
  α := 2
  U _ := (2:ℝ)^16
  norm j := (statNorm (distFreq j):ℝ)/scale
  positive _ _ := by simp [noShift]
  order := by decide
  Upos _ _ := by positivity
  npos _ _ := by positivity
  root _ _ := by norm_num
  moment := secondMoment

theorem statUnshifted (j : Fin grid) :
    conv χ.mass (statCertificate.shifts j).mass = χ.mass := unshifted

end
end Frodo.Security.Figure5Matching.Cert640
