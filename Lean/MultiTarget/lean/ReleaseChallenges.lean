import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The challenge and collision terms in the quantum reduction, multiplied by M.
The digest term U/M is accounted for separately. -/
namespace Frodo.Security.Release

private theorem challenge_factor {M N Q τ : ℝ}
    (hM : 1024 ≤ M) (hN : 1 ≤ N) (hQ : Q ≤ M / 32)
    (hτ : τ = 1 + N * (N - 1) / (2 * M^2)) :
    5 + 4 * (Q + N) / M ≤ (3 * τ)^2 := by
  have m : 0 < M := by linarith
  have q : Q / M ≤ 1 / 32 := (div_le_iff₀ m).mpr (by linarith)
  have a : 5 + 4 * (Q + N) / M ≤ 6 + 4 * (N / M) := by
    rw [mul_div_assoc, add_div]
    linarith only [q]
  apply a.trans
  by_cases hn : 2 ≤ N
  · have b : (N / M)^2 / 4 ≤ τ - 1 := by
      rw [hτ, add_sub_cancel_left]
      field_simp
      nlinarith
    have c : 1 + (N / M)^2 / 2 ≤ τ^2 := by
      nlinarith only [b, sq_nonneg (τ - 1)]
    nlinarith only [c, sq_nonneg (2 * (N / M) - 1), sq_nonneg (N / M)]
  · have b : N / M ≤ 1 / 2 := (div_le_iff₀ m).mpr (by linarith)
    have c : 1 ≤ τ := by
      rw [hτ]
      have : 0 ≤ N - 1 := by linarith
      exact le_add_of_nonneg_right (by positivity)
    nlinarith only [b, c]

private theorem collision_factor {M U β η Dpk : ℝ}
    (hM : 1024 ≤ M) (hU : 0 ≤ U) (hu : U < M)
    (hβ : β ≤ 1 / M^3) (hη : η ≤ 1 / M^3)
    (hpk : Dpk ≤ U * (1 / M^2 + η)) :
    M * (Dpk + β) ≤ 2 := by
  have m : 0 < M := by linarith
  have h : Dpk ≤ M * (1 / M^2 + 1 / M^3) := by
    apply hpk.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hη) hU).trans
      (mul_le_mul_of_nonneg_right hu.le (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add h hβ) m.le).trans
  field_simp
  nlinarith

/-- The scaled cost of replacing challenge seeds, repeated challenge pairs,
duplicate public keys and exceptional expansion tables. -/
theorem challenges_and_collisions {M N Q τ U β η Dpk : ℝ}
    (hM : 1024 ≤ M) (hN : 1 ≤ N) (hQ : Q ≤ M / 32)
    (hτ : τ = 1 + N * (N - 1) / (2 * M^2))
    (hU : 0 ≤ U) (hu : U < M)
    (hβ : β ≤ 1 / M^3) (hη : η ≤ 1 / M^3)
    (hpk : Dpk ≤ U * (1 / M^2 + η)) :
    2 * Real.sqrt (N * (5 + 4 * (Q + N) / M)) + 2 * (τ - 1) + M * (Dpk + β)
      ≤ 8 * τ * Real.sqrt N := by
  have m : 0 < M := by linarith
  have n : 0 ≤ N := by linarith
  have t : 0 ≤ τ := by
    rw [hτ]
    have : 0 ≤ N - 1 := by linarith
    positivity
  have seed := Real.sqrt_le_sqrt (challenge_factor hM hN hQ hτ)
  rw [Real.sqrt_sq (by positivity : 0 ≤ 3 * τ)] at seed
  have lower : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN
  rw [Real.sqrt_mul n]
  linarith only [mul_le_mul_of_nonneg_left seed (Real.sqrt_nonneg N),
    mul_le_mul_of_nonneg_left lower t, collision_factor hM hU hu hβ hη hpk]

end Frodo.Security.Release
