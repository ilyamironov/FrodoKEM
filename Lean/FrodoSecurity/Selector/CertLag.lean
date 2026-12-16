import Selector.CertParams

/-! The squared magnitude is a sum over 25 lags. All coefficients are
nonnegative rationals with one common denominator for each multiplier.
The integer calculation evaluates only the lower triangle of the square. -/

namespace Frodo.Security.Figure5Matching.Cert640
open Finset

def lagDen (x : ℕ) : ℕ := 65536^2 * 1045811^(24*x) * 1000000^(24*x)

private def atom (x i k : ℕ) : ℕ :=
  cnt (ix i).natAbs * cnt (ix k).natAbs *
  1045811^((i+k)*x) * 1000000^((48-(i+k))*x)

private def diagonal (x l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => diagonal x l k + atom x (k+l) k

def lagNum (x l : ℕ) : ℕ :=
  (if l = 0 then 1 else 2) * diagonal x l (25-l)

theorem lagDen_pos (x : ℕ) : 0 < lagDen x := by
  unfold lagDen
  positivity

private theorem diagonal_eq (x l n : ℕ) :
    diagonal x l n = ∑ k ∈ range n, atom x (k+l) k := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih => rw [diagonal, sum_range_succ, ih]

private theorem lag_triangle (n : ℕ) (g : ℕ → ℕ → ℝ)
    (sym : ∀ i k, g i k = g k i) :
    ∑ i ∈ range n, ∑ k ∈ range n, g i k =
    ∑ l ∈ range n, ∑ k ∈ range (n-l), (if l = 0 then 1 else 2) * g (k+l) k := by
  let h (i k : ℕ) := if k ≤ i then g i k else 0
  let r (i k : ℕ) := if k < i then g i k else 0
  have split (i k : ℕ) : g i k = h i k + r k i := by
    by_cases t : k ≤ i
    · simp [h, r, t, not_lt.mpr t]
    · simp [h, r, t, lt_of_not_ge t, sym i k]
  have e : (∑ i ∈ range n, ∑ k ∈ range n, g i k) =
      ∑ i ∈ range n, ∑ k ∈ range n, (h i k + r i k) := by
    conv => lhs; arg 2; ext i; arg 2; ext k; rw [split]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i k => r k i)]
  rw [e, ← sum_range_diag_flip n (fun l k => (if l = 0 then 1 else 2) * g (k+l) k)]
  apply sum_congr rfl
  intro i hi
  have small : (∑ k ∈ range (i+1), (h i k + r i k)) =
      ∑ k ∈ range n, (h i k + r i k) := by
    refine sum_subset (range_mono (mem_range.mp hi)) ?_
    intro k _ hk
    have gt := Nat.le_of_not_lt (mt mem_range.mpr hk)
    simp [h, r, show ¬ k ≤ i by omega, show ¬ k < i by omega]
  rw [← small, ← sum_range_reflect (fun k => h i k + r i k)]
  apply sum_congr rfl
  intro l hl
  have le : l ≤ i := Nat.le_of_lt_succ (mem_range.mp hl)
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel le]
  by_cases hl0 : l = 0
  · simp [hl0, h, r]
  · simp [hl0, h, r, show i-l < i by omega, two_mul]

private theorem tilt_eq (x i k : ℕ) (h : i+k ≤ 48) :
    tilt ^ ((ix i + ix k) * (x:ℤ)) =
    (1045811:ℝ)^((i+k)*x) * 1000000^((48-(i+k))*x) /
      (1045811^(24*x) * 1000000^(24*x)) := by
  have e : (ix i + ix k) * (x:ℤ) = (((i+k)*x:ℕ):ℤ) - (((24*x):ℕ):ℤ) := by
    unfold ix
    push_cast
    ring
  have q : (i+k)*x + (48-(i+k))*x = 24*x + 24*x := by
    rw [← Nat.add_mul, Nat.add_sub_of_le h, ← Nat.add_mul]
  rw [e, zpow_sub₀ (show tilt ≠ 0 by norm_num [tilt]), zpow_natCast, zpow_natCast,
    tilt, div_pow, div_pow]
  field_simp
  rw [← pow_add, q, pow_add, sq]

private theorem atom_eq (x i k : ℕ) (h : i+k ≤ 48) :
    (cnt (ix i).natAbs:ℝ) / 65536 * ((cnt (ix k).natAbs:ℝ)/65536) *
    tilt ^ ((ix i + ix k) * (x:ℤ)) = (atom x i k:ℝ) / lagDen x := by
  rw [tilt_eq x i k h]
  unfold atom lagDen
  push_cast
  ring

theorem lag_group (x : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25,
      ((cnt (ix i).natAbs:ℝ) / 65536 * ((cnt (ix k).natAbs:ℝ)/65536) *
      tilt ^ ((ix i + ix k) * (x:ℤ))) * f (((ix i - ix k)*(x:ℤ)).natAbs)) =
    ∑ l ∈ Finset.range 25, ((lagNum x l:ℝ) / lagDen x) * f (l*x) := by
  let g (i k : ℕ) := ((cnt (ix i).natAbs:ℝ) / 65536 * ((cnt (ix k).natAbs:ℝ)/65536) *
    tilt ^ ((ix i + ix k) * (x:ℤ))) * f (((ix i - ix k)*(x:ℤ)).natAbs)
  have sym (i k : ℕ) : g i k = g k i := by
    unfold g
    rw [mul_comm (_ / _) (_ / _), add_comm (ix i) (ix k),
      ← neg_sub (ix k) (ix i), neg_mul, Int.natAbs_neg]
  rw [lag_triangle 25 g sym]
  refine sum_congr rfl ?_
  intro l hl
  unfold lagNum
  rw [diagonal_eq, Nat.cast_mul, Nat.cast_sum, mul_sum, sum_div, sum_mul]
  apply sum_congr rfl
  intro k hk
  have eq : ix (k+l) - ix k = (l:ℤ) := by simp [ix]
  have small : k+l+k ≤ 48 := by
    simp only [mem_range] at hk hl
    omega
  unfold g
  rw [atom_eq x (k+l) k small, eq, Int.natAbs_mul]
  simp only [Int.natAbs_natCast, apply_ite Nat.cast, Nat.cast_one, Nat.cast_ofNat]
  ring

end Frodo.Security.Figure5Matching.Cert640
