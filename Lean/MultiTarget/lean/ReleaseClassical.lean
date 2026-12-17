import SecurityProofs.Figure5.ResidualNumbers
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last arithmetic step of the classical reduction, equation (2).
Here g, f, d count public derivation queries, final hashes and decapsulation
attempts. The parameter M counts messages, and salts and seeds each have
M² possible values. -/
namespace Frodo.Security.Figure5Matching
noncomputable section

private theorem salt_slots (N : ℕ) {M : ℝ} (hM : 2 ≤ M) :
    (N : ℝ) ≤ (1 + (N.choose 2 : ℝ) / M^2) * M := by
  have hm : 0 < M := by linarith
  field_simp
  cases N with
  | zero => simp; positivity
  | succ n =>
    have hn : (n + 1) * n = (n + 1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq n 1
    have hp : ((n : ℝ) + 1) * n = ((n + 1).choose 2 : ℝ) * 2 := by
      exact_mod_cast hn
    push_cast
    nlinarith only [hp, sq_nonneg ((n:ℝ) - M + 1/2), sq_nonneg (M - 2), hM]

/-- The expanded classical bound from the proof notes, with the duplicate
and spread estimates kept separate, implies (2) for every query budget. -/
theorem classical_compact (u N : ℕ) (M g f d A B p D η β : ℝ)
    (hM : 2 ≤ M) (hg : 0 ≤ g) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hA : A ≤ 1) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hη : η ≤ 1 / M^3) (hβ : β ≤ 1 / M^3)
    (hD : D ≤ (u.choose 2 : ℝ) * (1 / M^2 + η)) :
    let τ := 1 + (N.choose 2 : ℝ) / M^2
    let U : ℝ := u.choose 2
    A ≤ B + g*p + ((g+f+d)*τ + U)/M +
        (N*(2*g+f+2*d) + 3*(N.choose 2 : ℝ))/M^3 + D + d*(1/M^2 + β) →
    A ≤ B + g*p + ((g+f+d+3)*τ + U)/M := by
  intro τ U full
  let s := g+f+d
  by_cases trivialBound : 1 ≤ B + g*p + ((s+3)*τ + U)/M
  · exact hA.trans trivialBound
  have hm : 0 < M := by linarith
  have ht : 1 ≤ τ := le_add_of_nonneg_right (by positivity)
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have room : (s+3)*τ + U < M := by
    apply (div_lt_one hm).mp
    linarith only [trivialBound, hB, mul_nonneg hg hp]
  have hst : s*τ ≤ M := by linarith only [room, ht, hu]
  have hud : U+d ≤ M-3 := by
    have dt : d ≤ s := by unfold s; linarith
    linarith only [room, ht, dt, mul_le_mul_of_nonneg_left ht hs]
  have overlap : (N:ℝ)*(2*g+f+2*d) ≤ 2*M^2 := by
    calc
      _ ≤ τ*M*(2*s) := mul_le_mul (salt_slots N hM) (by unfold s; linarith)
        (by positivity) (by positivity)
      _ = s*τ*(2*M) := by ring
      _ ≤ M*(2*M) := mul_le_mul_of_nonneg_right hst (by positivity)
      _ = _ := by ring
  have pairs : (N*(2*g+f+2*d) + 3*(N.choose 2 : ℝ))/M^3 ≤ (2 + 3*(τ-1))/M := by
    unfold τ
    field_simp
    linarith only [overlap]
  have rest : D + d*(1/M^2 + β) ≤ 1/M := by
    calc
      _ ≤ U*(1/M^2 + 1/M^3) + d*(1/M^2 + 1/M^3) :=
        add_le_add (hD.trans (mul_le_mul_of_nonneg_left (by linarith only [hη]) hu))
          (mul_le_mul_of_nonneg_left (by linarith only [hβ]) hd)
      _ = (U+d)*(1/M^2 + 1/M^3) := by ring
      _ ≤ (M-3)*(1/M^2 + 1/M^3) := mul_le_mul_of_nonneg_right hud (by positivity)
      _ ≤ _ := by field_simp; linarith only [hm]
  simp only [div_eq_mul_inv] at full pairs rest ⊢
  linarith only [full, pairs, rest]

/-- Specialize the actual overhead from cca_shared_weighted to salted
FrodoKEM. D is the duplicate-key probability, W the weighted failure
contribution and T the expected maximum ciphertext probability. -/
theorem classical_compact_of_overhead (u N M g f d : ℕ) (A B p D W T η β : ℝ)
    (hM : 2 ≤ M) (hA : A ≤ 1) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hη : η ≤ 1 / (M:ℝ)^3) (hβ : β ≤ 1 / (M:ℝ)^3)
    (hD : D ≤ (u.choose 2 : ℝ) * (1 / (M:ℝ)^2 + η))
    (hW : W ≤ g * p) (hT : T ≤ 1 / (M:ℝ)^2 + β)
    (full : A ≤ B + overhead u N g f d M (M^2) M M + D + W + d*T) :
    let τ := 1 + (N.choose 2 : ℝ) / (M:ℝ)^2
    A ≤ B + g*p + (((g:ℝ)+f+d+3)*τ + (u.choose 2 : ℝ))/M := by
  have hm : 2 ≤ (M:ℝ) := by exact_mod_cast hM
  refine classical_compact u N M g f d A B p D η β hm
    (Nat.cast_nonneg g) (Nat.cast_nonneg f) (Nat.cast_nonneg d) hA hB hp hη hβ hD ?_
  refine (full.trans (add_le_add (add_le_add le_rfl hW)
    (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg d)))).trans_eq ?_
  unfold overhead residualCost Figure5EarlierFinal.bound
  push_cast
  have pos : 0 < (M:ℝ) := by linarith
  field_simp
  ring

end
end Frodo.Security.Figure5Matching
