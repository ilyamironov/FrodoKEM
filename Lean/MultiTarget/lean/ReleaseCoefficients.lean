import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer coefficients for the quantum reduction

The lemmas here start at the scalar loss in the section “Choosing the
constants” of PublicOracles.md. The large one-pass case uses the refined
leading term (80/3)t². The small case allows the original 32t².
-/

namespace Frodo.Security.ReleaseCoefficients

private theorem amp_le {t L : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ L)
    (hL : L ≤ Real.sqrt (2*t) + 1) :
    64 * (4*L^2 - 1) * t / 3 ≤ (512/3)*t^2 + (512/3)*Real.sqrt (2*t)*t + 64*t := by
  have h : L^2 ≤ 2*t + 2*Real.sqrt (2*t) + 1 := by
    have hs := pow_le_pow_left₀ hl hL 2
    linarith only [hs, Real.sq_sqrt (show 0 ≤ 2*t by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h ht]

/-- Both coefficients in the column for at least 2^26 queries. -/
theorem large {Q d t L : ℝ} (hq : 0 ≤ Q) (hd : 0 ≤ d) (sum : Q+d=t)
    (ht : 2^26 ≤ t) (hl : 0 ≤ L) (hL : L ≤ Real.sqrt (2*t) + 1) :
    (80/3)*t^2 + 16*Q*Real.sqrt d + 75*d + 8*t ≤ 32*t^2 ∧
    64*(4*L^2-1)*t/3 + 16*Q*Real.sqrt d + 75*d + 8*t ≤ 171*t^2 := by
  have tn : 0 ≤ t := by linarith
  have t2 := mul_le_mul_of_nonneg_right ht tn
  have rd : Real.sqrt d ≤ t/8192 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [sum,hq,t2]⟩
  have rt : Real.sqrt (2*t) ≤ t/4096 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [t2,tn]⟩
  have mixed := mul_le_mul (show Q ≤ t by linarith) rd (Real.sqrt_nonneg _) tn
  have dt : d ≤ t := by linarith
  constructor
  · linarith only [t2,tn,mixed,dt]
  · linarith only [t2,tn,mixed,dt,amp_le tn hl hL,mul_le_mul_of_nonneg_right rt tn]

/-- The small-budget estimates also hold above the cutoff. The two cases
are the only possibilities for an integer t ≥ 2 and L = ⌈√(2t)⌉. -/
theorem small {Q d t L : ℝ} (hq : 0 ≤ Q) (hd : 0 ≤ d) (sum : Q+d=t)
    (cases : t = 2 ∧ L = 2 ∨ 3 ≤ t) (hl : 0 ≤ L) (hL : L ≤ Real.sqrt (2*t) + 1) :
    32*t^2 + 16*Q*Real.sqrt d + 75*d + 8*t ≤ 100*t^2 ∧
    64*(4*L^2-1)*t/3 + 16*Q*Real.sqrt d + 75*d + 8*t ≤ 400*t^2 := by
  have ht : 2 ≤ t := by rcases cases with h | h <;> linarith
  have tn : 0 ≤ t := by linarith
  have t2 := mul_le_mul_of_nonneg_right ht tn
  have rd : Real.sqrt d ≤ t :=
    Real.sqrt_le_iff.mpr ⟨tn, by linarith only [sum,hq,t2,tn]⟩
  have mixed := mul_le_mul (show Q ≤ t by linarith) rd (Real.sqrt_nonneg _) tn
  have dt : d ≤ t := by linarith
  constructor
  · linarith only [t2,tn,mixed,dt]
  · rcases cases with ⟨rfl,rfl⟩ | ht3
    · linarith only [mixed,dt]
    · have t3 := mul_le_mul_of_nonneg_right ht3 tn
      have rt : Real.sqrt (2*t) ≤ 5*t/6 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [t3,tn]⟩
      linarith only [t3,tn,mixed,dt,amp_le tn hl hL,mul_le_mul_of_nonneg_right rt tn]

/-- Residual cost when t = 1, in units of τ/M. All three profiles have
M ≥ 2^128, though 1024 already suffices. -/
theorem single {M : ℝ} (hM : 1024 ≤ M) :
    16*(1+2*Real.sqrt 2) + 32/M + 2*Real.sqrt (5+8/M) + 1/M^2 < 66 := by
  have mp : 0 < M := by linarith
  have a : Real.sqrt 2 ≤ 283/200 := by rw [Real.sqrt_le_iff]; norm_num
  have b : 32/M ≤ 1/32 := (div_le_iff₀ mp).mpr (by linarith)
  have c : 8/M ≤ 1/128 := (div_le_iff₀ mp).mpr (by linarith)
  have r : Real.sqrt (5+8/M) ≤ 9/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have s : 1/M^2 ≤ 1/1024 := by
    apply (div_le_iff₀ (by positivity : 0 < M^2)).mpr
    linarith [mul_le_mul_of_nonneg_right hM mp.le]
  linarith

/-- The constants in (3), including the integer rounding of the
amplification parameter. Here Q and d may be any nonnegative reals
whose sum is an integer t ≥ 2. -/
theorem coefficients {Q d : ℝ} {t : ℕ} (hq : 0 ≤ Q) (hd : 0 ≤ d)
    (sum : Q+d = (t:ℝ)) (ht : 2 ≤ t) :
    let L : ℝ := ↑(max 1 ⌈Real.sqrt (2*(t:ℝ))⌉₊)
    let extra := 16*Q*Real.sqrt d + 75*d + 8*(t:ℝ)
    (80/3)*(t:ℝ)^2 + extra ≤ (if 2^26 ≤ t then 32 else 100 : ℝ)*(t:ℝ)^2 ∧
    64*(4*L^2-1)*t/3 + extra ≤ (if 2^26 ≤ t then 171 else 400 : ℝ)*(t:ℝ)^2 := by
  intro L extra
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have hL : L ≤ Real.sqrt (2*(t:ℝ)) + 1 := by
    unfold L
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [Real.sqrt_nonneg (2*(t:ℝ))])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  by_cases hc : 2^26 ≤ t
  · rw [ite_eq_left hc, ite_eq_left hc]
    obtain ⟨one, amp⟩ := large hq hd sum (by exact_mod_cast hc) hl hL
    unfold extra
    exact ⟨by linarith only [one], by linarith only [amp]⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    have cases : (t:ℝ) = 2 ∧ L = 2 ∨ 3 ≤ (t:ℝ) := by
      rcases ht.eq_or_lt with rfl | h
      · left
        have sq : Real.sqrt (2 * (2:ℝ)) = 2 := by
          rw [← sq, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        unfold L
        norm_num at sq
        norm_num [sq]
      · right
        exact_mod_cast (show 3 ≤ t from h)
    obtain ⟨one, amp⟩ := small hq hd sum cases hl hL
    unfold extra
    exact ⟨by linarith only [one, sq_nonneg (t:ℝ)], by linarith only [amp]⟩

end Frodo.Security.ReleaseCoefficients
