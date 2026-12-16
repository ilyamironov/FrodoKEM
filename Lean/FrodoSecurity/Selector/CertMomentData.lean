import Selector.CertParams

/-! The symmetric five-point smoothing law used at frequency j on
the 2048-point grid.
All moment computations use natural numbers and upward rounding. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
open Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def shiftDen : ℕ := 16777216

private def atom (a j : ℕ) : ℕ :=
  a * shiftDen * (213 - j^2) / (2000000 * 213)

private def first (j : ℕ) : ℕ := atom 217564 j
private def second (j : ℕ) : ℕ := atom 231223 j
private def middle (j : ℕ) : ℕ := shiftDen - 2 * first j - 2 * second j

private theorem parts (j : ℕ) :
    middle j + 2 * first j + 2 * second j = shiftDen ∧ 0 < middle j := by
  unfold middle first second atom shiftDen
  omega

private def neighbors (i k : ℕ) : ℕ :=
  cnt (i+k) + cnt (i-k+(k-i))

/-- Numerator of the convolved mass at ±i in units of
1/(65536 * 2^24). -/
def rho (j i : ℕ) : ℕ :=
  middle j * cnt i + first j * neighbors i 1 + second j * neighbors i 2

private def ratio (j i m : ℕ) : ℕ :=
  cnt i * shiftDen * m / rho j i + 1

private def term (j i m : ℕ) : ℕ := rho j i * ratio j i m ^ 433

private def addTerms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addTerms f n + f n

/-- Integer comparison for the moment bound with denominator scale^433. -/
def momentOK (j : ℕ) (M : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (addTerms (fun i => term j (ix i).natAbs (M (ix i).natAbs)) 25 ≤
    65536 * shiftDen * n ^ 433)

private theorem term_sum (j : ℕ) (M : ℕ → ℕ) (n : ℕ) (h : momentOK j M n = true) :
    (∑ i ∈ range 25, term j (ix i).natAbs (M (ix i).natAbs)) ≤
      65536 * shiftDen * n ^ 433 := by
  have add (f : ℕ → ℕ) (k : ℕ) : addTerms f k = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp [addTerms]
    | succ k ih => rw [addTerms, ih, sum_range_succ]
  unfold momentOK at h
  rw [decide_eq_true_eq, add] at h
  exact h

private theorem round_ratio (j i m : ℕ) :
    cnt i * shiftDen * m ≤ rho j i * ratio j i m := by
  by_cases hi : cnt i = 0
  · simp [hi]
  have hp : 0 < rho j i := by
    unfold rho
    have := (parts j).2
    positivity
  unfold ratio
  rw [Nat.mul_add, Nat.mul_one]
  have h := Nat.mod_add_div (cnt i * shiftDen * m) (rho j i)
  have lt := Nat.mod_lt (cnt i * shiftDen * m) hp
  omega

noncomputable section

private def point (a x : X) (k : ℕ) : ℝ := if x = a then (k:ℝ)/shiftDen else 0

private def smoothMass (j : ℕ) (x : X) : ℝ :=
  point 0 x (middle j) + (point 1 x (first j) + point (-1) x (first j)) +
    (point 2 x (second j) + point (-2) x (second j))

def smooth (j : ℕ) : Law X where
  mass := smoothMass j
  nonneg x := by
    have nn (a : X) (k : ℕ) : 0 ≤ point a x k := by unfold point; split <;> positivity
    exact add_nonneg (add_nonneg (nn ..) (add_nonneg (nn ..) (nn ..)))
      (add_nonneg (nn ..) (nn ..))
  total := by
    have hp (a : X) (k : ℕ) : (∑ x : X, point a x k) = (k:ℝ)/shiftDen := by
      simp [point]
    simp only [smoothMass, sum_add_distrib, hp]
    have h : (middle j : ℝ) + 2 * first j + 2 * second j = shiftDen := by
      exact_mod_cast (parts j).1
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← two_mul, ← two_mul, h]
    exact div_self (by norm_num [shiftDen])

theorem smooth_pos (j : ℕ) : 0 < (smooth j).mass 0 := by
  change 0 < smoothMass j 0
  have h := (parts j).2
  have nn (a : X) (k : ℕ) : 0 ≤ point a 0 k := by unfold point; split <;> positivity
  apply add_pos_of_pos_of_nonneg _ (add_nonneg (nn ..) (nn ..))
  apply add_pos_of_pos_of_nonneg _ (add_nonneg (nn ..) (nn ..))
  simp [point, shiftDen, h]

end

end Frodo.Security.Figure5Matching.Cert640
