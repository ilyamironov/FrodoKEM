import Selector.Column

/-!
# One fresh failure query and a public filter

A fair hidden bit selects the displayed key (0) or an independent key (1).
The test guesses 0 exactly when its public filter bit and the failure bit
agree. Advantage is absolute winning bias over 1/2. Filter randomness is
independent of the fresh encryption coins, including conditional on the key.

This file checks the probability calculations, including tightness in a
binary example. It does not implement encryption or model running time.
-/

noncomputable section
namespace FilterBias

open GHS25.Selector.Shift
open GHS25.Selector.Shift.Law (avg avg_const)

variable {K : Type*} [Fintype K] (μ : Law K)

private theorem avg_sub (f g : K → ℝ) :
    avg μ (fun k => f k - g k) = avg μ f - avg μ g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

/-- Probability of agreement of independent bits with success rates x and y. -/
def agreement (x y : ℝ) := x * y + (1 - x) * (1 - y)

/-- a(k) is the filter's acceptance probability on the public part of k.
d(k) is the conditional failure probability for a fixed message and fresh coins. -/
def bias (a d : K → ℝ) : ℝ :=
  let real := avg μ (fun k => agreement (a k) (d k))
  let independent := avg μ (fun k => avg μ (fun j => agreement (a k) (d j)))
  |(real + (1 - independent)) / 2 - 1/2|

private theorem avg_agreement (a d : K → ℝ) :
    avg μ (fun k => agreement (a k) (d k)) =
    1 - avg μ a - avg μ d + 2 * avg μ (fun k => a k * d k) := by
  have eq (k : K) : agreement (a k) (d k) = 1 - a k - d k - (-2) * (a k * d k) := by
    unfold agreement
    ring
  simp only [eq, avg_sub, avg_const, ← Law.mul_avg]
  ring

/-- The winning bias is the absolute covariance. -/
theorem bias_eq (a d : K → ℝ) :
    bias μ a d = |avg μ (fun k => a k * d k) - avg μ a * avg μ d| := by
  have independent (x : ℝ) :
      avg μ (fun j => agreement x (d j)) = agreement x (avg μ d) := by
    rw [avg_agreement μ (fun _ => x) d, avg_const, ← Law.mul_avg]
    unfold agreement
    ring
  have prod : avg μ (fun k => a k * avg μ d) = avg μ a * avg μ d :=
    (μ.avg_mul a (avg μ d)).symm
  simp only [bias, independent, avg_agreement, avg_const, prod]
  congr 1
  ring

/-- Apply the bias bound to a public filter that accepts with probability
at most 1/u. The proof works for every positive real scale u. -/
theorem filter_bound (a d : K → ℝ) {u η : ℝ} (hu : 0 < u)
    (hd : ∀ k, 0 ≤ d k) (mass : avg μ a ≤ 1/u) (h : bias μ a d ≤ η) :
    u * avg μ (fun k => a k * d k) ≤ avg μ d + u * η := by
  have pos : 0 ≤ avg μ d := Finset.sum_nonneg fun k _ => mul_nonneg (μ.nonneg k) (hd k)
  have hm : u * avg μ a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hu).mp mass
  rw [bias_eq] at h
  have he := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hu.le
  have hd' := mul_le_mul_of_nonneg_right hm pos
  linarith only [he, hd']

namespace Binary

/-!
The public flag W is true with probability p. For any classical query,
the failure probability given W is b if flagged and zero otherwise.
This describes the oracle after averaging over an independent hidden
uniform nonce target, when failure requires both the flag and a target hit.
-/

variable {p b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)

def flags : Law Bool where
  mass w := if w then p else 1-p
  nonneg w := by cases w <;> simp [hp, hp']
  total := by simp

def accept (w : Bool) : ℝ := if w then 1 else 0
def failure (b : ℝ) (w : Bool) := b * accept w

theorem flag_mean : avg (flags hp hp') accept = p := by
  simp [avg, flags, accept]

theorem failure_mean (b : ℝ) : avg (flags hp hp') (failure b) = p*b := by
  simp [avg, flags, failure, accept]

theorem joint_mean (b : ℝ) :
    avg (flags hp hp') (fun w => accept w * failure b w) = p*b := by
  simp [avg, flags, failure, accept]

theorem flag_bias (hb : 0 ≤ b) :
    bias (flags hp hp') accept (failure b) = p*b*(1-p) := by
  rw [bias_eq, joint_mean, flag_mean, failure_mean, ← one_sub_mul, mul_comm (1-p), abs_of_nonneg]
  exact mul_nonneg (mul_nonneg hp hb) (sub_nonneg.mpr hp')

/-- For each displayed flag w and reply bit f, g w f is the probability of
guessing the displayed key. The two hypotheses have the same public flag
law. Only the conditional probability of a failure reply differs. -/
def responseBias (g : Bool → Bool → ℝ) (b : ℝ) : ℝ :=
  let output (w : Bool) (x : ℝ) := x * g w true + (1-x) * g w false
  let real := avg (flags hp hp') (fun w => output w (failure b w))
  let independent := avg (flags hp hp') (fun w => output w (p*b))
  |(real + (1-independent)) / 2 - 1/2|

/-- The equality test is optimal among all randomized postprocessings
of the public flag and the one reply bit in this binary experiment. -/
theorem optimal (hb : 0 ≤ b) (g : Bool → Bool → ℝ)
    (hg : ∀ w z, 0 ≤ g w z ∧ g w z ≤ 1) :
    responseBias hp hp' g b ≤ bias (flags hp hp') accept (failure b) := by
  have pos := mul_nonneg (mul_nonneg hp hb) (sub_nonneg.mpr hp')
  let t := (g true true - g true false - g false true + g false false) / 2
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_le]
    constructor <;> linarith only [hg true true, hg true false, hg false true, hg false false]
  have eq : responseBias hp hp' g b = |p*b*(1-p)*t| := by
    unfold responseBias
    apply congrArg abs
    simp [avg, flags, failure, accept, t]
    ring
  rw [eq, abs_mul, abs_of_nonneg pos, flag_bias hp hp' hb]
  exact mul_le_of_le_one_right pos ht

/-- At p = 1/u, the public filter reaches equality in the bound even
when the bias is the optimal one in this binary experiment. -/
theorem sharp {u : ℝ} (hu : 0 < u) (h : p = 1/u) (hb : 0 ≤ b) :
    avg (flags hp hp') accept = 1/u ∧
    u * avg (flags hp hp') (fun w => accept w * failure b w) = b ∧
    avg (flags hp hp') (failure b) + u * bias (flags hp hp') accept (failure b) = b := by
  rw [flag_mean, joint_mean, failure_mean, flag_bias hp hp' hb, h]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp
  ring

end Binary
end FilterBias
