import Selector.Frodo

/-! The real tilted convolution used in the one-shift proof. The signed lift is
only used on the support of χ. All row indices and offsets are ordinary
integers, not residues modulo a Fourier grid. -/
namespace GHS25.Selector.OneShift
open Shift
noncomputable section
variable {X : Type} [Fintype X]

def mgf (χ : Law X) (v : X → ℤ) (z : ℝ) (x : ℤ) : ℝ :=
  ∑ y, χ.mass y * z ^ (x * v y)

def kernel (χ : Law X) (v : X → ℤ) (z : ℝ) (x : ℕ) (y : X) : ℝ :=
  χ.mass y * z ^ ((x:ℤ) * v y) / mgf χ v z x

def step (χ : Law X) (v : X → ℤ) (z : ℝ) (x : ℕ) (f : ℤ → ℝ) (d : ℤ) : ℝ :=
  ∑ y, kernel χ v z x y * f (d - (x:ℤ) * v y)

def overshoot (z : ℝ) (d : ℤ) : ℝ :=
  z^d * ((if d ≤ 0 then 1 else 0) + (if d < 0 then 1 else 0))

def run (χ : Law X) (v : X → ℤ) (z : ℝ) : List ℕ → (ℤ → ℝ) → (ℤ → ℝ)
  | [], f => f
  | x :: xs, f => step χ v z x (run χ v z xs f)

def mags {m : ℕ} (v : X → ℤ) (xs : Fin m → X) : List ℕ :=
  List.ofFn fun i => (v (xs i)).natAbs

def weight (χ : Law X) (v : X → ℤ) (z : ℝ) (x : X) : ℝ := mgf χ v z (v x)

theorem mgf_pos (χ : Law X) (v : X → ℤ) {z : ℝ} (hz : 0 < z) (x : ℤ) : 0 < mgf χ v z x := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < χ.mass y := by
    by_contra! h
    exact one_pos.not_ge (χ.total.symm.trans_le (Finset.sum_nonpos fun i _ => h i))
  exact Finset.sum_pos' (fun i _ => mul_nonneg (χ.nonneg i) (zpow_pos hz _).le)
    ⟨y, Finset.mem_univ y, mul_pos hy (zpow_pos hz _)⟩

theorem kernel_nonneg (χ : Law X) (v : X → ℤ) {z : ℝ} (hz : 0 < z) (x : ℕ) (y : X) :
    0 ≤ kernel χ v z x y :=
  div_nonneg (mul_nonneg (χ.nonneg y) (zpow_pos hz _).le) (mgf_pos χ v hz _).le

theorem kernel_sum (χ : Law X) (v : X → ℤ) {z : ℝ} (hz : 0 < z) (x : ℕ) :
    ∑ y, kernel χ v z x y = 1 := by
  unfold kernel
  rw [← Finset.sum_div]
  exact div_self (mgf_pos χ v hz x).ne'

end
end GHS25.Selector.OneShift
