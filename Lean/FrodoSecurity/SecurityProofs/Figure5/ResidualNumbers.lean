import SecurityProofs.Figure5.MatchingCCA
import SecurityProofs.Figure5.ResidualDummy

/-! Numerical costs of classical address overlaps, separately from the
PKE advantage, duplicate public keys, correctness and ciphertext spread. -/
namespace Frodo.Security.Figure5Matching
noncomputable section

/-- Later final-hash guesses, dummy-message overlaps and collisions of
honest digests at distinct public keys. The last four arguments are the
cardinalities of the message, salt, prekey and digest spaces. -/
def residualCost (u N g f d m s k dig : ℕ) : ℝ :=
  ((f+d : ℕ) : ℝ) * (1 + (N.choose 2 : ℝ) / s) / k +
    ((g : ℝ) * (1 + (N.choose 2 : ℝ) / s) / m +
      ((N : ℝ)*g + N.choose 2) / ((m : ℝ)*s)) +
    (u.choose 2 : ℝ) / dig

/-- Include overlaps at challenge issuance. -/
def overhead (u N g f d m s k dig : ℕ) : ℝ :=
  Figure5EarlierFinal.bound N (g+d) (f+d) m s k + residualCost u N g f d m s k dig

theorem overhead640 :
    overhead (2^32) (2^32*2^64) (2^64) (2^64) (2^64) (2^128) (2^256) (2^128) (2^128) <
      7/2^65 + 1/2^127 := by
  unfold overhead residualCost Figure5EarlierFinal.bound
  rw [Nat.choose_two_right, Nat.choose_two_right]
  norm_num

theorem overhead640_one_user :
    overhead 1 (2^64) (2^64) (2^64) (2^64) (2^128) (2^256) (2^128) (2^128) <
      3/2^64 + 1/2^191 := by
  unfold overhead residualCost Figure5EarlierFinal.bound
  rw [Nat.choose_two_right, Nat.choose_two_right]
  norm_num

theorem overhead640_single :
    overhead 1 1 (2^64) (2^64) (2^64) (2^128) (2^256) (2^128) (2^128) <
      3/2^64 + 1/2^317 := by
  unfold overhead residualCost Figure5EarlierFinal.bound
  rw [Nat.choose_two_right, show (317 : ℕ) = 256 + 61 by rfl, pow_add]
  norm_num

end
end Frodo.Security.Figure5Matching
