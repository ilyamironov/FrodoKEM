import Selector.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.Prod

/-!
# A finite Fourier envelope for one decoded entry

The grid need not cover the support. The character sum is zero or the grid
size and is always the grid size at the target atom. The proof uses only
finite sums, including the two geometric tails.
-/

open Finset

noncomputable section
namespace GHS25.Selector.Envelope

variable {L : ℕ} {ω : ℂ} {z : ℝ}

def root (L : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)

theorem root_pow (hL : 0 < L) : root L ^ L = 1 := by
  unfold root
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne')]
  exact Complex.exp_two_pi_mul_I

private theorem swap_power (ω : ℂ) (n : ℤ) (j : ℕ) :
    (ω ^ j) ^ n = (ω ^ n) ^ j := by
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

private theorem grid (hω : ω ^ L = 1) (n : ℤ) :
    ∑ j : Fin L, (ω ^ n) ^ j.val = if ω ^ n = 1 then (L : ℂ) else 0 := by
  classical
  have ht : (ω ^ n) ^ L = 1 := by rw [← swap_power, hω, one_zpow]
  by_cases hn : ω ^ n = 1
  · simp [hn]
  · rw [Fin.sum_univ_eq_sum_range (fun i => (ω ^ n) ^ i), geom_sum_eq hn, ht]
    simp [hn]

private theorem filter_atom (hω : ω ^ L = 1) (hL : 0 < L) (hz : 0 < z)
    {p : ℝ} (hp : 0 ≤ p) (a b : ℤ) :
    L * z ^ a * (if b = a then p else 0) ≤
      (∑ j : Fin L, (ω ^ j.val) ^ (-a) * ((p : ℂ) * ((z : ℂ) * ω ^ j.val) ^ b)).re := by
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, zero_pow hL.ne'] at hω
    exact zero_ne_one hω
  have eq : (∑ j : Fin L, (ω ^ j.val) ^ (-a) * ((p : ℂ) * ((z : ℂ) * ω ^ j.val) ^ b)) =
      (p : ℂ) * (z : ℂ) ^ b * ∑ j : Fin L, (ω ^ (b - a)) ^ j.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← swap_power, sub_eq_add_neg, zpow_add₀ (pow_ne_zero _ hω0), mul_zpow]
    ring
  rw [eq, grid hω, ← Complex.ofReal_zpow]
  by_cases hba : b = a
  · subst b
    simp [-Complex.ofReal_zpow]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hba, mul_zero]
    split
    · simp [-Complex.ofReal_zpow]
      exact mul_nonneg (mul_nonneg hp (zpow_pos hz b).le) (by positivity)
    · simp

variable {Ω : Type*} [Fintype Ω]

/-- The finite transform of an integer random variable. -/
def transform (p : Ω → ℝ) (Z : Ω → ℤ) (z : ℝ) (ω : ℂ) (j : Fin L) : ℂ :=
  ∑ x, (p x : ℂ) * ((z : ℂ) * ω ^ j.val) ^ (Z x)

def atom (p : Ω → ℝ) (Z : Ω → ℤ) (a : ℤ) : ℝ :=
  ∑ x, if Z x = a then p x else 0

def tail (p : Ω → ℝ) (Z : Ω → ℤ) (a : ℤ) : ℝ :=
  ∑ x, if a ≤ Z x then p x else 0

theorem atom_le {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (Z : Ω → ℤ)
    (hω : ω ^ L = 1) (hL : 0 < L) (hz : 0 < z) (a : ℤ) :
    atom p Z a ≤ z ^ (-a) * ((∑ j : Fin L, ‖transform p Z z ω j‖) / L) := by
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hω hL.ne'
  have h : L * z ^ a * atom p Z a ≤ ∑ j : Fin L, ‖transform p Z z ω j‖ := by
    unfold atom
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun x _ => filter_atom hω hL hz (hp x) a (Z x))) ?_
    simp only [Complex.re_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [← Complex.re_sum, ← mul_sum]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, norm_zpow, norm_pow, hnorm, one_pow, one_zpow, one_mul]
    exact le_rfl
  rw [zpow_neg, le_inv_mul_iff₀ (zpow_pos hz a), le_div_iff₀ (by positivity : (0 : ℝ) < L)]
  rwa [mul_comm _ (L : ℝ), ← mul_assoc]

/-- Finite support lets us bound the right tail with a finite geometric
sum, even when the integer support exceeds the size of the Fourier grid. -/
theorem tail_le {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (Z : Ω → ℤ)
    (hω : ω ^ L = 1) (hL : 0 < L) (hz : 1 < z) (a : ℤ) :
    tail p Z a ≤ z ^ (-a) * (z / (z - 1)) *
      ((∑ j : Fin L, ‖transform p Z z ω j‖) / L) := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  let n := univ.sup (fun x => (Z x - a).toNat) + 1
  let d := (∑ j : Fin L, ‖transform p Z z ω j‖) / (L : ℝ)
  have hd : 0 ≤ d := div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hg : ∑ i ∈ range n, z⁻¹ ^ i ≤ z / (z - 1) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
      (inv_nonneg.mpr hz0.le) (inv_lt_one_of_one_lt₀ hz)
    rw [Finset.range_eq_Ico]
    refine h.trans_eq ?_
    rw [pow_zero, show 1 - z⁻¹ = (z - 1) / z by field_simp]
    simp
  calc
    _ ≤ ∑ i ∈ range n, atom p Z (a + i) := by
      unfold tail atom
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      have hn : (Z x - a).toNat ∈ range n :=
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun x => (Z x - a).toNat) hx))
      have hn' := single_le_sum (f := fun i : ℕ => if Z x = a + i then p x else 0)
        (fun i _ => by split <;> simp [hp]) hn
      by_cases hs : a ≤ Z x
      · rw [ite_eq_left hs]
        have hv : Z x = a + ((Z x - a).toNat : ℤ) := by omega
        rw [ite_eq_left hv] at hn'
        exact hn'
      · rw [ite_eq_right hs]
        exact sum_nonneg fun _ _ => by split <;> simp [hp]
    _ ≤ ∑ i ∈ range n, z ^ (-a) * d * z⁻¹ ^ i := by
      apply sum_le_sum
      intro i _
      refine (atom_le hp Z hω hL hz0 (a + i)).trans_eq ?_
      rw [neg_add, zpow_add₀ hz0.ne', zpow_neg _ (i : ℤ), zpow_natCast, inv_pow]
      exact mul_right_comm _ _ _
    _ ≤ z ^ (-a) * (z / (z - 1)) * d := by
      rw [← mul_sum, mul_right_comm _ (z / (z - 1))]
      exact mul_le_mul_of_nonneg_left hg (mul_nonneg (zpow_pos hz0 _).le hd)

variable {X : Type*} {N : ℕ}

/-- Independent row and the final additive word. -/
def mass (χ : X → ℝ) (y : (Fin N → X) × X) : ℝ :=
  (∏ i, χ (y.1 i)) * χ y.2

/-- Integer noise before reduction modulo q. The lift v is only required
to be odd on the support of the noise law. -/
def residual (v : X → ℤ) (x : Fin N → X) (y : (Fin N → X) × X) : ℤ :=
  v y.2 + ∑ i, v (y.1 i) * v (x i)

variable [Fintype X]

/-- Magnitude of the one-coordinate tilted Fourier transform. -/
def magnitude (χ : X → ℝ) (v : X → ℤ) (z : ℝ) (ω : ℂ) (j : Fin L) (r : ℤ) : ℝ :=
  ‖∑ y, (χ y : ℂ) * ((z : ℂ) * ω ^ j.val) ^ (v y * r)‖

def mark (χ : X → ℝ) (v : X → ℤ) (z : ℝ) (ω : ℂ) (j : Fin L) (x : X) : ℝ :=
  magnitude χ v z ω j (v x)

def coeff (χ : X → ℝ) (v : X → ℤ) (z : ℝ) (ω : ℂ) (T : ℤ) (j : Fin L) : ℝ :=
  (z ^ (-T) * (z + 1) / (L * (z - 1))) * magnitude χ v z ω j 1

theorem mark_nonneg (χ : X → ℝ) (v : X → ℤ) (z : ℝ) (ω : ℂ) (j : Fin L) (x : X) :
    0 ≤ mark χ v z ω j x := norm_nonneg _

theorem coeff_nonneg (χ : X → ℝ) (v : X → ℤ) (hz : 1 < z) (ω : ℂ) (T : ℤ) (j : Fin L) :
    0 ≤ coeff χ v z ω T j := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have htz : 0 < z - 1 := sub_pos.mpr hz
  apply mul_nonneg _ (norm_nonneg _)
  positivity

private theorem power_sum {w : ℂ} (hw : w ≠ 0) (s : Finset (Fin N)) (f : Fin N → ℤ) :
    w ^ (∑ i ∈ s, f i) = ∏ i ∈ s, w ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hw, ih]

/-- Factoring the finite transform across the entire fresh tape retains
one extra factor for the independent constant term. -/
theorem factor (χ : X → ℝ) (v : X → ℤ) (x : Fin N → X)
    (hω : ω ≠ 0) (hz : 0 < z) (j : Fin L) :
    ‖transform (mass χ) (residual v x) z ω j‖ =
      magnitude χ v z ω j 1 * ∏ i, mark χ v z ω j (x i) := by
  let w := (z : ℂ) * ω ^ j.val
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne') (pow_ne_zero _ hω)
  have hid : transform (mass χ) (residual v x) z ω j =
      (∑ y, (χ y : ℂ) * w ^ (v y * (1 : ℤ))) *
      ∏ i, ∑ y, (χ y : ℂ) * w ^ (v y * v (x i)) := by
    unfold transform
    rw [Fintype.sum_prod_type, Fintype.prod_sum (κ := fun _ : Fin N => X)]
    rw [mul_sum]
    apply sum_congr rfl
    intro ys _
    rw [sum_mul]
    apply sum_congr rfl
    intro y _
    change ((↑((∏ i, χ (ys i)) * χ y) : ℂ) * w ^ (v y + ∑ i, v (ys i) * v (x i))) = _
    rw [Complex.ofReal_mul, Complex.ofReal_prod, zpow_add₀ hw, power_sum hw,
      mul_one, prod_mul_distrib]
    ring
  rw [hid, norm_mul, norm_prod]
  rfl

/-- Negating a whole row preserves its law. We allow a non-odd
integer lift at unsupported residues such as q/2. -/
theorem symmetric [AddCommGroup X] {χ : X → ℝ} {v : X → ℤ}
    (hs : ∀ x, χ (-x) = χ x) (hv : ∀ x, χ x ≠ 0 → v (-x) = -v x)
    (x : Fin N → X) (a : ℤ) :
    tail (mass χ) (fun y => -residual v x y) a = tail (mass χ) (residual v x) a := by
  unfold tail
  rw [← Equiv.sum_comp (Equiv.neg ((Fin N → X) × X))
    (fun y => if a ≤ residual v x y then mass χ y else 0)]
  apply sum_congr rfl
  intro y _
  change (if a ≤ -residual v x y then mass χ y else 0) =
    (if a ≤ residual v x (-y) then mass χ (-y) else 0)
  have hp : mass χ (-y) = mass χ y := by simp [mass, hs]
  rw [hp]
  by_cases hy : mass χ y = 0
  · simp [hy]
  have hy' := mul_ne_zero_iff.mp hy
  have h0 : v (-y.2) = -v y.2 := hv _ hy'.2
  have hi (i : Fin N) : v (-(y.1 i)) = -v (y.1 i) :=
    hv _ ((prod_ne_zero_iff.mp hy'.1) i (mem_univ i))
  have hneg : residual v x (-y) = -residual v x y := by
    simp only [residual, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, h0, hi, neg_mul,
      sum_neg_distrib, neg_add]
  rw [hneg]

/-- The decoder accepts all residuals in [-T,T). The endpoint asymmetry
accounts for the second tail starting one unit later. The estimate is
pointwise in the fixed key column x. -/
theorem pointwise [AddCommGroup X] {χ : X → ℝ} {v : X → ℤ} {T : ℤ} {r : ℝ}
    (hχ : ∀ x, 0 ≤ χ x) (hs : ∀ x, χ (-x) = χ x)
    (hv : ∀ x, χ x ≠ 0 → v (-x) = -v x)
    (hω : ω ^ L = 1) (hL : 0 < L) (hz : 1 < z) (x : Fin N → X)
    (ht : r ≤ tail (mass χ) (residual v x) T +
       tail (mass χ) (fun y => -residual v x y) (T + 1)) :
    r ≤ ∑ j : Fin L, coeff χ v z ω T j * ∏ i, mark χ v z ω j (x i) := by
  have hp (y : (Fin N → X) × X) : 0 ≤ mass χ y :=
    mul_nonneg (prod_nonneg fun i _ => hχ (y.1 i)) (hχ y.2)
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, zero_pow hL.ne'] at hω
    exact zero_ne_one hω
  rw [symmetric hs hv] at ht
  refine (ht.trans (add_le_add (tail_le hp (residual v x) hω hL hz T)
    (tail_le hp (residual v x) hω hL hz (T + 1)))).trans_eq ?_
  rw [← add_mul, neg_add, zpow_add₀ hz0.ne', zpow_neg _ (1 : ℤ), zpow_one]
  have eq : z ^ (-T) * (z / (z - 1)) + z ^ (-T) * z⁻¹ * (z / (z - 1)) =
      z ^ (-T) * (z + 1) / (z - 1) := by
    have h1 : 0 < z - 1 := sub_pos.mpr hz
    field_simp
  rw [eq, ← mul_div_assoc, div_mul_eq_mul_div]
  simp only [coeff, factor χ v x hω0 hz0, mul_assoc]
  rw [← mul_sum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end GHS25.Selector.Envelope
end
