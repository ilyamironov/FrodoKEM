import SecurityProofs.Shared.DeferredSampling

/-! Salt multiplicity for adaptive classical challenges. The potential counts
one plus the equal pairs already seen, reserving the expected contribution of
pairs with at least one future slot. It bounds every current salt multiplicity
and is unchanged in expectation by a fresh challenge. -/
namespace Frodo.Security.MatchingSalt
open DeferredSampling
open scoped Classical
noncomputable section

variable {S : Type}

private def hits (past : List S) (s : S) : ℕ :=
  (past.filter (fun z => decide (z = s))).length

private def equalPairs : List S → ℕ
  | [] => 0
  | x :: xs => equalPairs xs + hits xs x

/-- Current equal pairs plus the budget for possible future pairs. The
subtraction is in the reals, making the one-step identity unconditional. -/
def potential (N : ℕ) (S : Type) [Fintype S] (past : List S) : ℝ :=
  1 + (equalPairs past : ℝ) +
    ((N.choose 2 : ℝ) - past.length.choose 2) / Fintype.card S

theorem initial (N : ℕ) (S : Type) [Fintype S] :
    potential N S [] = 1 + (N.choose 2 : ℝ) / Fintype.card S := by
  simp [potential, equalPairs]

/-- All occurrences beyond the first supply distinct equal pairs. -/
private theorem hits_le (past : List S) (s : S) : hits past s ≤ 1 + equalPairs past := by
  induction past with
  | nil => simp [hits]
  | cons x xs ih =>
    by_cases h : x = s
    · subst x
      simp [hits, equalPairs]
      omega
    · simp [hits, equalPairs, h] at ih ⊢
      omega

private theorem current_le [Fintype S] (N : ℕ) (past : List S) (h : past.length ≤ N) :
    1 + (equalPairs past : ℝ) ≤ potential N S past := by
  have b : (past.length.choose 2 : ℝ) ≤ N.choose 2 := by
    exact_mod_cast Nat.choose_le_choose 2 h
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr b) (Nat.cast_nonneg _))

theorem potential_nonneg [Fintype S] (N : ℕ) (past : List S) (h : past.length ≤ N) :
    0 ≤ potential N S past :=
  (add_nonneg zero_le_one (Nat.cast_nonneg _)).trans (current_le N past h)

theorem dominates [Fintype S] [DecidableEq S] (N : ℕ) (past : List S)
    (h : past.length ≤ N) (s : S) :
    ((past.filter (fun z => decide (z = s))).length : ℝ) ≤ potential N S past := by
  have eq : (past.filter (fun z => decide (z = s))).length = hits past s := by
    unfold hits
    congr 2
    funext z
    by_cases hz : z = s <;> simp [hz]
  rw [eq]
  apply le_trans _ (current_le N past h)
  exact_mod_cast hits_le past s

private theorem mean_hits [Fintype S] [Nonempty S] (past : List S) :
    mean (fun s => (hits past s : ℝ)) = past.length / (Fintype.card S : ℝ) := by
  induction past with
  | nil => simp [hits]
  | cons x xs ih =>
    have point (s : S) : (hits (x :: xs) s : ℝ) =
        hits xs s + (if x = s then (1 : ℝ) else 0) := by
      by_cases h : x = s <;> simp [hits, h]
    simp_rw [point]
    rw [mean_add_pointwise, ih]
    simp [mean, add_div]

/-- Draw a uniform salt only when a challenge is issued. This identity holds
for every fixed prefix, even when the next call depends on the entire past. -/
theorem step [Fintype S] [Nonempty S] (N : ℕ) (past : List S) :
    mean (fun s => potential N S (s :: past)) = potential N S past := by
  have point (s : S) : potential N S (s :: past) =
      (hits past s : ℝ) + (potential N S past - past.length / (Fintype.card S : ℝ)) := by
    simp only [potential, equalPairs, Nat.cast_add, List.length_cons,
      Nat.choose_succ_succ past.length 1, Nat.choose_one_right]
    ring
  simp_rw [point]
  rw [mean_add_const, mean_hits]
  ring

/-- The classical hidden-prekey rejection charge for 2^96 challenge slots,
2^64 decapsulations, 128-bit prekeys and 256-bit salts. -/
theorem frodo640 :
    (2 : ℝ)^64 * (1 + (((2 : ℕ)^96).choose 2 : ℝ) / 2^256) / 2^128 <
      1 / 2^64 + 1 / 2^129 := by
  rw [Nat.choose_two_right]
  norm_num

end
end Frodo.Security.MatchingSalt
