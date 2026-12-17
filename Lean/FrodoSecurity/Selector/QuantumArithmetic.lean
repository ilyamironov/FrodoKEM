import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Arithmetic for two adaptive quantum Figure 5 bounds

The caps for the public depth and query count are both three times the
decapsulation cap. We reserve 2⁻²⁷ for the guessing part of the stopped
test and 2⁻²⁷ for all other additive charges together.
-/

namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024

local notation "U" => (2^32 : ℕ)

/-- Message bits k, integer lower bound t on negative log failure probability,
decapsulation cap d, challenges per user c, and CPA multiplier exponent m. -/
def SmallerBudget (k t d c m : ℕ) : Prop :=
  (k = 128 ∧ t = 138 ∧ d = 2^32 ∧ c = 2^5  ∧ m = 37) ∨
  (k = 192 ∧ t = 199 ∧ d = 2^64 ∧ c = 2^32 ∧ m = 69)

variable {k t d c m : ℕ}
local notation "Q" => (3*d : ℕ)
local notation "N" => (U*c : ℕ)
local notation "G" => (2*Q+Q+N : ℕ)

private theorem smallerClock (budget : SmallerBudget k t d c m) {P : ℝ} (hp : 0 ≤ P) :
    4*Real.sqrt (((Q:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*
      (P+(1+((N).choose 2:ℝ)/((2^(2*k):ℕ):ℝ))/((2^k:ℕ):ℝ))) ≤
      2^m * Real.sqrt P + 1/2^27 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), add_sq, mul_pow, Real.sq_sqrt hp]
  rcases budget with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    norm_num [Nat.choose_two_right] <;> linarith only [hp, Real.sqrt_nonneg P]

private theorem smallerIssue (budget : SmallerBudget k t d c m) :
    Real.sqrt (4/((2^(2*k)*2^k:ℕ):ℝ)+8*((2*Q+d+N:ℕ):ℝ)/((2^k*2^(2*k):ℕ):ℝ)) ≤
      1/2^150 := by
  apply Real.sqrt_le_iff.mpr
  rcases budget with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> norm_num

/-- Substitution in the normalized CCA bound. κ, a and b are the public-key
collision mass, failure bound, and probability of an exceptional table. -/
theorem smallerNumbers (budget : SmallerBudget k t d c m) {P κ a b : ℝ}
    (hp : 0 ≤ P) (hk : κ ≤ 2^63 / 2^(2*k))
    (ha : a ≤ 1 / 2^t) (hb : b ≤ 1 / 2^t) :
    4*Real.sqrt (((Q:ℝ)+d)*((2*Q+2*d:ℕ):ℝ)*
      (P+(1+((N).choose 2:ℝ)/((2^(2*k):ℕ):ℝ))/((2^k:ℕ):ℝ))) +
    κ + ((U).choose 2:ℝ) / ((2^k:ℕ):ℝ) +
    2*((d:ℝ)*((G+d:ℕ):ℝ)*(4*Real.sqrt 2*Real.sqrt (1/2^(2*k))) +
      (d:ℝ)*(4*Real.sqrt (1/2^(2*k))) +
      8*((G:ℝ)+d)^2*(U:ℝ)*a + b) +
    2*(N:ℝ)*(2*Real.sqrt (4/((2^(2*k)*2^k:ℕ):ℝ)+8*((2*Q+d+N:ℕ):ℝ)/((2^k*2^(2*k):ℕ):ℝ))) +
    ((N).choose 2:ℝ)/(((2^k:ℕ):ℝ)*((2^(2*k):ℕ):ℝ)) ≤ 2^m * Real.sqrt P + 1/2^26 := by
  have hc := smallerClock budget hp
  have hi := smallerIssue budget
  have ht : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hs : Real.sqrt ((1:ℝ)/2^(2*k)) ≤ 1/2^k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm k]
  have hj := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
      hs (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 4*2))
    (by positivity : 0 ≤ (d:ℝ)*((G+d:ℕ):ℝ))
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
    (Nat.cast_nonneg (α:=ℝ) d)
  have hf := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8*((G:ℝ)+d)^2*(U:ℝ))
  have hbranch := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hj hr) hf) hb)
    (by norm_num : (0:ℝ) ≤ 2)
  have hiss := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2*(N:ℝ))
  apply (add_le_add_left (add_le_add (add_le_add (add_le_add_left
    (add_le_add hc hk) _) hbranch) hiss) _).trans
  rcases budget with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    norm_num [Nat.choose_two_right] <;> linarith only

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
