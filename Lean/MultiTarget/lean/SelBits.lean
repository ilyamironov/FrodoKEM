import Signed640

/-! Numerical consequences of a query-weighted failure rate. The comparison
uses the same FrodoKEM-640 budgets and CPA tests as the statistical bound.
A 134-bit upper bound suffices to attain the best possible hundredth of a
bit in each mode given the unchanged guessing terms. -/
namespace Frodo.Security.SeedOnly.Wire.Bits640
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Rewind
open Frodo.KEM (Profile)
open scoped Classical
open private split pow_eq from SignedBits
open private gap overhead onceFee ampFee combine from Signed640
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

private theorem rounded (y e : ℝ) (n k m : ℕ) (x r : ℝ)
    (sum : e = (n:ℝ) + x) (nz : k ≠ 0) (frac : x * k = (m:ℝ))
    (bound : r^k ≤ 1/2^m) (hy : y ≤ r / 2^n) :
    y ≤ (2:ℝ)^(-e) := by
  rw [sum,split]
  refine hy.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply le_of_pow_le_pow_left₀ nz (by positivity)
  rw [pow_eq k m x frac]
  exact bound

private theorem weak_root {δ : ℝ} (rate : δ ≤ (2:ℝ)^(-(126.35:ℝ))) :
    Real.sqrt δ ≤ 96036/10^24 := by
  have hv : (2:ℝ)^(-(0.35:ℝ)) ≤ 78459/10^5 := by
    apply le_of_pow_le_pow_left₀ (show 20 ≠ 0 by decide) (by norm_num)
    rw [pow_eq 20 7 0.35 (by norm_num)]
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,rate.trans ?_⟩
  rw [show (126.35:ℝ) = (↑(126:ℕ) : ℝ) + 0.35 by norm_num,split]
  exact (div_le_div_of_nonneg_right hv (by positivity)).trans (by norm_num)

theorem guessing_floor {τ : ℝ} (ht : 1 < τ) :
    (2:ℝ)^(-(55:ℝ)) < 32*(2^34)^2*τ/2^128 ∧
    (2:ℝ)^(-(52.59:ℝ)) < 64*((4*185364^2-1)/3)*2^34*τ/2^128 := by
  constructor
  · rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    linarith only [ht]
  · have hv : (2:ℝ)^(-(0.59:ℝ)) < 665/1000 := by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
        (by decide : (100:ℕ) ≠ 0)).mp
      rw [pow_eq 100 59 0.59 (by norm_num)]
      norm_num
    rw [show (52.59:ℝ) = (↑(52:ℕ) : ℝ) + 0.59 by norm_num,split]
    apply lt_trans (div_lt_div_of_pos_right hv (by positivity))
    norm_num
    linarith only [ht]

variable (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Ietf.Primitives) (u c Q d L : ℕ) (hL : 1 ≤ L)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32) (hle : L = 185364)
    (P : Public.Mode → ℝ) {x δ : ℝ}

include level variant hu hc hQ hd hle

/-- This threshold already reaches both rounded guessing limits. -/
theorem selected134 (rate : δ ≤ (2:ℝ)^(-(134:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(52.58:ℝ))) := by
  have hb : Real.sqrt δ ≤ 1/2^67 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, rate.trans ?_⟩
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  apply combine p level variant base u c Q d L hL hu hc hQ hd hle P _ _ _ hb _ _ h
  · apply rounded _ _ 54 100 99 0.99 (50347/10^5) <;> norm_num [overhead,gap,onceFee]
  · apply rounded _ _ 52 50 29 0.58 (66896/10^5) <;> norm_num [overhead,gap,ampFee]

/-- A weaker selection bound also gives an improvement over the union and
statistical bounds. -/
theorem selected126 (rate : δ ≤ (2:ℝ)^(-(126.35:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(54.08:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(52.36:ℝ))) := by
  apply combine p level variant base u c Q d L hL hu hc hQ hd hle P _ _ _ (weak_root rate) _ _ h
  · apply rounded _ _ 54 25 2 0.08 (94605/10^5) <;> norm_num [overhead,gap,onceFee]
  · apply rounded _ _ 52 25 9 0.36 (77916/10^5) <;> norm_num [overhead,gap,ampFee]

theorem selected137 (rate : δ ≤ (2:ℝ)^(-(137.352:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(52.58:ℝ))) :=
  selected134 p level variant base u c Q d L hL hu hc hQ hd hle P
    (rate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) h

theorem selected138 (rate : δ ≤ (2:ℝ)^(-(138.352:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(52.58:ℝ))) :=
  selected134 p level variant base u c Q d L hL hu hc hQ hd hle P
    (rate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) h

theorem selected1377 (rate : δ ≤ (2:ℝ)^(-(137.7:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(52.58:ℝ))) :=
  selected134 p level variant base u c Q d L hL hu hc hQ hd hle P
    (rate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))) h

end
end Frodo.Security.SeedOnly.Wire.Bits640
