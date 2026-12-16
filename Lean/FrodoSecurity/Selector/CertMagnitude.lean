import Selector.CertSupport

/-! Squaring the tilted Fourier transform pairs two independent sampler
words. Their sum determines the tilt and their difference the phase. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector
open scoped ComplexConjugate GHS25.Selector.Shift.Frodo
noncomputable section

private theorem root_power (L j : ℕ) (a : ℤ) :
    (Envelope.root L ^ j) ^ a =
      Complex.exp (↑(2 * Real.pi * ((a : ℝ) * j) / L) * Complex.I) := by
  unfold Envelope.root
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private theorem cos_natAbs (L j : ℕ) (a : ℤ) :
    Real.cos (2 * Real.pi * ((a : ℝ) * j) / L) =
      Real.cos (2 * Real.pi * ((a.natAbs * j : ℕ) : ℝ) / L) := by
  have eq : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← Real.cos_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg Real.pi_pos.le, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),
    abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L), Nat.cast_mul, eq]

private theorem phase (L j : ℕ) (a b : ℤ) :
    ((Envelope.root L ^ j) ^ a * conj ((Envelope.root L ^ j) ^ b)).re =
      Real.cos (2 * Real.pi * (((a-b).natAbs * j : ℕ) : ℝ) / L) := by
  rw [root_power, root_power, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, ← cos_natAbs,
    ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem pair (L j : ℕ) (z p q : ℝ) (hz : z ≠ 0) (a b x : ℤ) :
    ((p * ((z : ℂ) * Envelope.root L ^ j) ^ (a*x)) *
      conj (q * ((z : ℂ) * Envelope.root L ^ j) ^ (b*x))).re =
    (p * q * z ^ ((a+b)*x)) *
      Real.cos (2 * Real.pi * ((((a-b)*x).natAbs * j : ℕ) : ℝ) / L) := by
  rw [mul_zpow, mul_zpow, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, add_mul, sub_mul,
    zpow_add₀ hz, ← phase, ← Complex.re_ofReal_mul]
  simp only [Complex.ofReal_mul]
  congr 1
  ring

private theorem norm_sq_sum {I : Type} (s : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ k ∈ s, (f i * conj (f k)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, map_sum, Finset.sum_mul, Complex.re_sum]
  simp only [Finset.mul_sum, Complex.re_sum]

/-- The exact 25-by-25 real expansion, suitable for rational upper bounds. -/
theorem mag_sq (j : Fin grid) (x : ℤ) :
    (Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j x)^2 =
      ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25,
      ((cnt (ix i).natAbs : ℝ) / 65536 * ((cnt (ix k).natAbs : ℝ) / 65536) *
        tilt ^ ((ix i + ix k) * x)) *
        Real.cos (2 * Real.pi * (((ix i - ix k)*x).natAbs * j.val : ℕ) / grid) := by
  unfold Envelope.magnitude
  rw [sum_support _ (by intro a ha; simp [ha]), norm_sq_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [mass_ix i (Finset.mem_range.mp hi), mass_ix k (Finset.mem_range.mp hk),
    lift_ix i (Finset.mem_range.mp hi), lift_ix k (Finset.mem_range.mp hk)]
  exact pair _ _ _ _ _ (by norm_num [tilt]) _ _ _

/-- Sign reversal leaves the magnitude unchanged by sampler symmetry. -/
theorem mag_neg (j : Fin grid) (x : ℤ) :
    Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j (-x) =
      Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j x := by
  unfold Envelope.magnitude
  apply congrArg (fun z : ℂ => ‖z‖)
  rw [← Equiv.sum_comp (Equiv.neg X)]
  apply Finset.sum_congr rfl
  intro a _
  have symm : χ.mass (-a) = χ.mass a := wordLaw_symm prof a
  change (χ.mass (-a) : ℂ) * ((tilt : ℂ) * Envelope.root grid ^ j.val) ^
    (lift (-a) * -x) = _
  rw [symm]
  by_cases ha : χ.mass a = 0
  · simp [ha]
  · rw [lift_odd a ha, neg_mul_neg]

end
end Frodo.Security.Figure5Matching.Cert640
