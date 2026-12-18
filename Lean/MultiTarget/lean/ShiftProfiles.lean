import ShiftKernel
import Selector.FigureSelection

/-!
# One-shift parameters and final numerical comparison

The shift is a law on actual Frodo residues, not on a truncated interval.
`conv_shiftLaw` expresses its convolution by the seven terms used in the
one-dimensional moment calculation. `scalar_bound` takes separate upper
bounds on the exceptional term, the moment coefficient and the transfer
cost. It does not certify the computation of those three inputs.
-/
namespace GHS25.Selector.OneShift
open Frodo.Algebraic
open Frodo.KEM (Profile)
open Shift
noncomputable section

/-- Integer data from the one-shift table. `s1`, `s2`, `s5` count each sign
separately. `k1`, `k2`, `k3` are the minimum absolute-value counts. -/
structure ShiftParams where
  tiltNum : ℕ
  alpha : ℕ
  s1 : ℕ
  s2 : ℕ
  s5 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  cNum : ℕ

def params (p : Profile) : ShiftParams :=
  match p.level with
  | .l640  => ⟨1045634, 3000, 12907, 5798, 43, 190, 150, 100, 129099522⟩
  | .l976  => ⟨1066185, 1182, 14923, 2170,  4, 410, 290, 170, 106716092⟩
  | .l1344 => ⟨1177953,   63,  8501,    0,  0, 910, 400,  90,  94482385⟩

def tilt (p : Profile) : ℝ := (params p).tiltNum / 1000000
def order (p : Profile) : ℕ := (params p).alpha
def C (p : Profile) : ℝ := (params p).cNum / 2^31

theorem tilt_gt (p : Profile) : 1 < tilt p := by
  cases h : p.level <;> norm_num [tilt, params, h]

theorem order_gt (p : Profile) : 1 < order p := by
  cases h : p.level <;> norm_num [order, params, h]

theorem order_gt_real (p : Profile) : (1 : ℝ) < order p := by
  exact_mod_cast order_gt p

theorem C_pos (p : Profile) : 0 < C p := by
  cases h : p.level <;> norm_num [C, params, h]

/-! ## The 16-bit shift law -/

def centerCount (p : Profile) : ℕ :=
  65536 - 2 * ((params p).s1 + (params p).s2 + (params p).s5)

private def atom {X : Type} [DecidableEq X] (n : ℕ) (a x : X) : ℕ :=
  if x = a then n else 0

/-- Number of the 65536 equiprobable choices that give residue `x`. -/
def shiftCount (p : Profile) (x : Residue p.d) : ℕ :=
  atom (centerCount p) 0 x +
    (atom (params p).s1 1 x + atom (params p).s1 (-1) x) +
    (atom (params p).s2 2 x + atom (params p).s2 (-2) x) +
    (atom (params p).s5 5 x + atom (params p).s5 (-5) x)

theorem shiftCount_zero (p : Profile) : shiftCount p 0 = centerCount p := by
  have ne : (0 : Residue p.d) ≠ 1 ∧ (0 : Residue p.d) ≠ -1 ∧
      (0 : Residue p.d) ≠ 2 ∧ (0 : Residue p.d) ≠ -2 ∧
      (0 : Residue p.d) ≠ 5 ∧ (0 : Residue p.d) ≠ -5 := by
    obtain ⟨l, v, g⟩ := p
    cases l <;> exact of_decide_eq_true rfl
  obtain ⟨h1, hn1, h2, hn2, h5, hn5⟩ := ne
  simp only [shiftCount, atom, h1, hn1, h2, hn2, h5, hn5, ↓reduceIte, add_zero]

private theorem sum_atom {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (a : X) :
    ∑ x, atom n a x = n := by simp [atom]

def shiftLaw (p : Profile) : Law (Residue p.d) where
  mass x := (shiftCount p x : ℝ) / 65536
  nonneg x := by positivity
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    simp only [shiftCount, Finset.sum_add_distrib, sum_atom]
    cases h : p.level <;> norm_num [centerCount, params, h]

theorem shiftLaw_zero (p : Profile) : (shiftLaw p).mass 0 = (centerCount p : ℝ) / 65536 := by
  simp only [shiftLaw, shiftCount_zero]

theorem shiftLaw_zero_pos (p : Profile) : 0 < (shiftLaw p).mass 0 := by
  rw [shiftLaw_zero]
  cases h : p.level <;> norm_num [centerCount, params, h]

private theorem conv_atom {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    (f : X → ℝ) (x : X) (n : ℕ) (a : X) :
    (∑ y, f y * (atom n a (x - y) : ℝ)) = (n : ℝ) * f (x - a) := by
  have eq (y : X) : x - y = a ↔ y = x - a := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq', eq_comm]
  simp [atom, eq, mul_ite, mul_comm]

/-- The formula for ρ holds on the entire residue ring, including wraparound. -/
theorem conv_shiftLaw (p : Profile) (χ : Residue p.d → ℝ) (x : Residue p.d) :
    conv χ (shiftLaw p).mass x =
      ((centerCount p : ℝ) * χ x +
        (params p).s1 * (χ (x - 1) + χ (x + 1)) +
        (params p).s2 * (χ (x - 2) + χ (x + 2)) +
        (params p).s5 * (χ (x - 5) + χ (x + 5))) / 65536 := by
  have sub_neg (a : Residue p.d) : x - -a = x + a := sub_neg_eq_add x a
  simp only [conv, shiftLaw, shiftCount, Nat.cast_add, ← mul_div_assoc, ← Finset.sum_div,
    mul_add, Finset.sum_add_distrib, conv_atom, sub_zero, sub_neg]

/-! ## Inputs to the scalar comparison at 2^32 users -/

def etaCeil (p : Profile) : ℝ :=
  match p.level with
  | .l640 => 1 / 2^150
  | .l976 => 1 / 2^210
  | .l1344 => 1 / 2^262

def dCeil (p : Profile) : ℝ :=
  match p.level with
  | .l640 => 49 / 2^144
  | .l976 => 53 / 2^205
  | .l1344 => 469 / 2^260

def transferCeil (p : Profile) : ℝ :=
  match p.level with
  | .l640 => 1 / 2^143
  | .l976 => 1 / 2^210
  | .l1344 => 1 / 2^262

def targetBits (p : Profile) : ℝ :=
  match p.level with
  | .l640 => 137.35
  | .l976 => 198.27
  | .l1344 => 250.14

/-- Compare the two fractional powers by clearing their respective denominators.
`q` bounds 2^γ from above and `r` bounds 2^(-(t-n)) from below. -/
private theorem of_powers {s d γ t : ℝ} (α a : ℕ) (q : ℝ) (n k m : ℕ) (r : ℝ)
    (hα : α ≠ 0) (hγ : γ * α = a) (hq : 0 ≤ q) (hu : (2 : ℝ)^a ≤ q^α)
    (hd : 0 ≤ d) (hs : s + d * q ≤ r / 2^n)
    (hk : k ≠ 0) (ht : (t - n) * k = m) (hl : r^k ≤ 1 / 2^m) :
    s + d * (2 : ℝ)^γ ≤ (2 : ℝ)^(-t) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have upper : (2 : ℝ)^γ ≤ q := by
    apply le_of_pow_le_pow_left₀ hα hq
    rw [← Real.rpow_mul_natCast h2, hγ, Real.rpow_natCast]
    exact hu
  have lower : r ≤ (2 : ℝ)^(-(t - n)) := by
    apply le_of_pow_le_pow_left₀ hk (by positivity)
    rw [← Real.rpow_mul_natCast h2, neg_mul, ht, Real.rpow_neg h2, Real.rpow_natCast, ← one_div]
    exact hl
  calc
    _ ≤ s + d * q := add_le_add le_rfl (mul_le_mul_of_nonneg_left upper hd)
    _ ≤ r / 2^n := hs
    _ ≤ (2 : ℝ)^(-(t - n)) / 2^n := div_le_div_of_nonneg_right lower (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

set_option exponentiation.threshold 4096 in
/-- The factor is bounded at the exact order in each row, including order 63. -/
theorem ceilings_le (p : Profile) :
    transferCeil p + etaCeil p + dCeil p * (2 : ℝ)^(1 - (order p : ℝ)⁻¹) ≤
      (2 : ℝ)^(-targetBits p) := by
  cases h : p.level with
  | l640 =>
    apply of_powers 3000 2999 1.9996 137 20 7 0.784 <;>
      norm_num [transferCeil, etaCeil, dCeil, order, params, targetBits, h]
  | l976 =>
    apply of_powers 1182 1181 1.999 198 100 27 0.829 <;>
      norm_num [transferCeil, etaCeil, dCeil, order, params, targetBits, h]
  | l1344 =>
    apply of_powers 63 62 1.979 250 50 7 0.907 <;>
      norm_num [transferCeil, etaCeil, dCeil, order, params, targetBits, h]

/-- Price the one-shift bound with 2^32 users and a single DLWE gap ε.
The three dyadic ceilings are independent inputs, not a bound on their sum. -/
theorem scalar_bound (p : Profile) {ε η d L : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2^33)
    (hη : η ≤ etaCeil p) (hd : d ≤ dCeil p) (hL : L ≤ transferCeil p) :
    L + η + d * (1 + 2 * (2 : ℝ)^32 * ε) ^ (1 - (order p : ℝ)⁻¹) ≤
      (2 : ℝ)^(-targetBits p) := by
  have hbase : 1 + 2 * (2 : ℝ)^32 * ε ≤ 2 := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hε (by positivity))).trans (by norm_num)
  have hγ : 0 ≤ 1 - (order p : ℝ)⁻¹ := by
    cases h : p.level <;> norm_num [order, params, h]
  have hnn : 0 ≤ dCeil p := by unfold dCeil; split <;> positivity
  exact (add_le_add (add_le_add hL hη) (mul_le_mul hd
    (Real.rpow_le_rpow (by positivity) hbase hγ) (Real.rpow_nonneg (by positivity) _) hnn)).trans
      (ceilings_le p)

end
end GHS25.Selector.OneShift
