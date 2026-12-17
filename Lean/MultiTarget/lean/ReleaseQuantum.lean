import ReleaseChallenges
import ReleaseCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Collecting the quantum loss terms in (3)

All costs below are real. Q and d count transform calls and attempted
decapsulations. We work in units of 1/M to keep the collision and
challenge terms separate from the selection probability p.
-/
namespace Frodo.Security.ReleaseQuantum
noncomputable section

/-- The cross term vanishes for a single query. -/
private def linear (t : ℕ) : ℝ := if t = 1 then 63 else 75

private theorem failure {M τ p : ℝ} (q d : ℕ)
    (hm : 0 < M) (hd : 32*(d:ℝ) ≤ M) (ht : 1 ≤ τ) (hp : 0 ≤ p)
    (small : 16*(q:ℝ)^2*p ≤ 1) :
    M*8*((q:ℝ)*Real.sqrt (2*p) + d*(1+Real.sqrt τ)/M)^2 +
      16*(q*Real.sqrt d + d*(τ+2*Real.sqrt 2)) ≤
    M*(16*(q:ℝ)^2*p) + (16*q*Real.sqrt d + linear (q+d)*d)*τ := by
  let a := (q:ℝ) * Real.sqrt (2*p)
  let b := (d:ℝ) * (1 + Real.sqrt τ)
  have ht0 : 0 ≤ τ := by linarith
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have a2 : 8*a^2 = 16*(q:ℝ)^2*p := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have ma : a ≤ 3/8 := by nlinarith only [a2,small,sq_nonneg (a-3/8)]
  have sτ : Real.sqrt τ ≤ τ := by
    rw [Real.sqrt_le_iff]
    exact ⟨ht0, by nlinarith⟩
  have b2 : 8*b^2/M ≤ d*τ := by
    have e : (1+Real.sqrt τ)^2 ≤ 4*τ := by
      linarith only [Real.sq_sqrt ht0, sτ, ht]
    apply (div_le_iff₀ hm).mpr
    unfold b
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left hd (mul_nonneg hd0 ht0)]
  have mixed : 16*a*b ≤ (linear (q+d) - 63)*d*τ := by
    unfold linear
    split
    next he =>
      have h : q = 0 ∨ d = 0 := by omega
      rcases h with rfl | rfl <;> simp [a,b]
    next =>
      have mb : b ≤ d*(2*τ) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht, sτ]) hd0
      have bn : 0 ≤ b := by unfold b; positivity
      linarith only [mul_le_mul_of_nonneg_right ma bn,mb]
  have ext : 16*(τ+2*Real.sqrt 2) ≤ 62*τ := by
    have r : Real.sqrt 2 ≤ 23/16 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have scaling : M*8*(a+b/M)^2 = M*(8*a^2) + 16*a*b + 8*b^2/M := by
    field_simp
    ring
  change M*8*(a+b/M)^2 + _ ≤ _
  rw [scaling,a2]
  linarith only [b2, mixed, mul_le_mul_of_nonneg_left ext hd0,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (q:ℝ)*Real.sqrt d by positivity)]

inductive Mode | once | amplified

def length (t : ℕ) : ℝ := ↑(max 1 ⌈Real.sqrt (2*(t:ℝ))⌉₊)

/-- The signed monitor bound for one pass and the original bound for amplification. -/
def guess (mode : Mode) (t : ℕ) : ℝ :=
  match mode with
  | .once => (80/3)*(t:ℝ)^2
  | .amplified => 64*(4*(length t)^2-1)*t/3

def kappa (mode : Mode) (t : ℕ) : ℝ :=
  match mode with
  | .once => if 2^26 ≤ t then 32 else 100
  | .amplified => if 2^26 ≤ t then 171 else 400

private theorem cap (m : Mode) (q d : ℕ) :
    let t := q+d
    guess m t + (16*(q:ℝ)*Real.sqrt d + linear t*d + 8*(t:ℝ)) ≤ kappa m t*(t:ℝ)^2 := by
  intro t
  by_cases h : 2 ≤ t
  · have hl : linear t = 75 := by unfold linear; rw [ite_eq_right (by omega)]
    rw [hl]
    have hqd : (q:ℝ)+d = t := by unfold t; push_cast; rfl
    have c := ReleaseCoefficients.coefficients (Nat.cast_nonneg q) (Nat.cast_nonneg d) hqd h
    cases m
    · exact c.1
    · exact c.2
  · have len : length 1 = 2 := by
      have hh : ⌈Real.sqrt (2:ℝ)⌉₊ = 2 := by
        apply (Nat.ceil_eq_iff (by norm_num)).mpr
        constructor
        · norm_num
          exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        · norm_num [Real.sqrt_le_iff]
      norm_num [length,hh]
    unfold t at *
    have cases : (q=0 ∧ d=0) ∨ (q=1 ∧ d=0) ∨ (q=0 ∧ d=1) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases m <;> norm_num [linear,guess,kappa,len]


/-- Scalar form of the original expansion, with the refined one-pass
guess term. A is the CCA advantage and B includes the CPA multiplier.
U is the number of user pairs, N counts the challenge slots. -/
def expanded (m : Mode) (q d : ℕ) (M N U τ p Dpk β B : ℝ) : ℝ :=
  B + guess m (q+d)*τ/M +
  8*((q:ℝ)*Real.sqrt (2*p) + d*(1+Real.sqrt τ)/M)^2 +
  16/M*(q*Real.sqrt d + d*(τ+2*Real.sqrt 2)) +
  2/M*Real.sqrt (N*(5 + 4*(q+N)/M)) + (U + 2*(τ-1))/M + Dpk + β

set_option maxHeartbeats 1500000 in
/-- The scalar implication for (3). The premise is the bound for one
mode after averaging the signed differences. No relation between the
number of user pairs and the query budget is required. -/
theorem quantum_compact (m : Mode) (q d : ℕ) (M N U τ p Dpk β η A B : ℝ)
    (hM : 1024 ≤ M) (hN : 1 ≤ N) (hU : 0 ≤ U)
    (htau : τ = 1 + N*(N-1)/(2*M^2))
    (hp : 0 ≤ p) (hA : A ≤ 1) (hB : 0 ≤ B)
    (hβ : β ≤ 1/M^3) (hη : η ≤ 1/M^3) (hpk : Dpk ≤ U*(1/M^2+η))
    (full : A ≤ expanded m q d M N U τ p Dpk β B) :
    let t : ℕ := q+d
    A ≤ B + 16*(q:ℝ)^2*p + (kappa m t*τ*(t:ℝ)^2 + U)/M +
      (if N ≤ (t:ℝ)^2 then 0 else 8*τ*Real.sqrt N/M) := by
  intro t
  have hm : 0 < M := by linarith
  have ht : 1 ≤ τ := by
    have hn : 0 ≤ N-1 := by linarith
    rw [htau]
    exact le_add_of_nonneg_right (by positivity)
  have ht0 : 0 ≤ τ := by linarith
  have hk : 32 ≤ kappa m t := by cases m <;> simp only [kappa] <;> split <;> norm_num
  have hk0 : 0 ≤ kappa m t := by linarith
  let z := if N ≤ (t:ℝ)^2 then (0:ℝ) else 8*τ*Real.sqrt N/M
  have hz : 0 ≤ z := by unfold z; split <;> positivity
  change A ≤ B + 16*(q:ℝ)^2*p + (kappa m t*τ*(t:ℝ)^2 + U)/M + z
  by_cases big : 1 ≤ B + 16*(q:ℝ)^2*p + (kappa m t*τ*(t:ℝ)^2 + U)/M + z
  · exact hA.trans big
  have pos : 0 ≤ 16*(q:ℝ)^2*p := by positivity
  have num : 0 ≤ (kappa m t*τ*(t:ℝ)^2 + U)/M := by positivity
  have small : 16*(q:ℝ)^2*p ≤ 1 := by linarith only [big,hz,hB,num]
  have room : kappa m t*τ*(t:ℝ)^2 + U < M := by
    apply (div_lt_one hm).mp
    linarith only [big,hB,hz,pos]
  have lead : 32*(t:ℝ)^2 ≤ kappa m t*τ*(t:ℝ)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact hk.trans (le_mul_of_one_le_right hk0 ht)
  have low : (t:ℝ) ≤ (t:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos t with e|e
    · simp [e]
    have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast e
    nlinarith only [ht1]
  have sum : (t:ℝ) = q+(d:ℝ) := by unfold t; push_cast; rfl
  have less : 32*(t:ℝ) ≤ M := by linarith only [lead,room,hU,low]
  have qle : (q:ℝ) ≤ M/32 := by linarith only [sum,less,Nat.cast_nonneg (α:=ℝ) d]
  have dle : 32*(d:ℝ) ≤ M := by linarith only [sum,less,Nat.cast_nonneg (α:=ℝ) q]
  have hu : U < M := by linarith only [lead,room,sq_nonneg (t:ℝ)]
  have ch := Release.challenges_and_collisions hM hN qle htau hU hu hβ hη hpk
  have res : 8*τ*Real.sqrt N ≤ 8*τ*t + M*z := by
    unfold z
    split
    next hn =>
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hn⟩) (by positivity)
    next =>
      rw [mul_div_cancel₀ _ hm.ne']
      exact le_add_of_nonneg_left (by positivity)
  have cost := mul_le_mul_of_nonneg_right (cap m q d) ht0
  have err := failure q d hm dle ht hp small
  have scale := mul_le_mul_of_nonneg_left full hm.le
  unfold expanded at scale
  apply le_of_mul_le_mul_left _ hm
  unfold t at res ⊢
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
    mul_div_cancel₀ _ hm.ne', ← mul_assoc M (16/M), mul_div_cancel₀ _ hm.ne',
    ← mul_assoc M (2/M), mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'] at scale
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hm.ne']
  linarith only [scale, err, cost, res, ch]

end
end Frodo.Security.ReleaseQuantum
