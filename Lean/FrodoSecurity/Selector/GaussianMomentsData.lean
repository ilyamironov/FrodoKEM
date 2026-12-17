import Selector.Base
import Mathlib.Data.Int.Interval
import Selector.GaussianBinsData
import Selector.GaussianMomentsDefs

/-! # Integer arithmetic for the one-column distribution changes

All endpoints use denominator 2^104. This accounts for the 80-bit
rounded Gaussian bounds and the 24-bit shift sampler. The division
in each summand rounds up with less than or equal to one unit of loss.
-/
namespace Frodo.Security.Gaussian

def frodoCount (i : ℕ) : ℕ :=
  [9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1][i]?.getD 0

private def count (v j : ℕ) : ℕ := v * 2^24 * (213 - j^2) / (2000000 * 213)
def leftCount (j : ℕ) (modif : Bool) : ℕ :=
  count 217564 j - if modif then 110000 else 0
def rightCount (j : ℕ) (modif : Bool) : ℕ :=
  count 231223 j + if modif then 31200 else 0
def middleCount (j : ℕ) (modif : Bool) : ℕ :=
  2^24 - 2 * leftCount j modif - 2 * rightCount j modif

noncomputable def frodoMass (k : ℤ) : ℝ := (frodoCount k.natAbs : ℝ) / 65536

/-- A five-point convolution using the unmodified (false) or Gaussian (true) shifts. -/
noncomputable def shifted (f : ℤ → ℝ) (j : ℕ) (modif : Bool) (k : ℤ) : ℝ :=
  f k * (middleCount j modif / (2:ℝ)^24) +
  (f (k-1) + f (k+1)) * (leftCount j modif / (2:ℝ)^24) +
  (f (k-2) + f (k+2)) * (rightCount j modif / (2:ℝ)^24)

def normDen : ℕ := 2^104

def shiftedNum (f : ℕ → ℕ) (j : ℕ) (modif : Bool) (k : ℤ) : ℕ :=
  f k.natAbs * middleCount j modif +
  (f (k-1).natAbs + f (k+1).natAbs) * leftCount j modif +
  (f (k-2).natAbs + f (k+2).natAbs) * rightCount j modif

def shiftedFrodoNum (j : ℕ) (k : ℤ) : ℕ := shiftedNum frodoCount j false k * 2^64
def shiftedGaussNum (j : ℕ) (k : ℤ) : ℕ := shiftedNum lo j true k
def frodoNum (k : ℤ) : ℕ := frodoCount k.natAbs * 2^88
def residualNum (d c : ℕ) (k : ℤ) : ℕ :=
  (hi k.natAbs * 2^21 - c * (lo (k-d).natAbs + lo (k+d).natAbs)) * 2^3

def momentTerm (a p q : ℕ) : ℕ := p^a / q^(a-1) + 1

def sumTerms (f : ℤ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumTerms f n i + f ((i:ℤ)-n)

def numerator (p q : ℤ → ℕ) (n a : ℕ) : ℕ :=
  sumTerms (fun k => momentTerm a (p k) (q k)) n (2*n+1)

def revNum (d c a : ℕ) : ℕ := numerator (residualNum d c) frodoNum 12 a

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem check_reverse_11 : 2^32 * revNum 11 110 1024 ^1280 ≤ normDen^1280 := by
  decide +kernel

theorem check_reverse_13 :
    2^32 * revNum 13 49 50 ^1280 * 25^50 ≤ 43^50 * normDen^1280 := by
  decide +kernel

theorem check_forward : ∀ j : Fin 10,
    numerator (shiftedFrodoNum j) (shiftedGaussNum j) 14 2048 * 50 ≤ 53 * normDen := by
  decide +kernel

theorem check_shift : ∀ j : Fin 10, ∀ m : Bool,
    0 < middleCount j m ∧
    middleCount j m + 2 * leftCount j m + 2 * rightCount j m = 2^24 := by
  decide +kernel

theorem check_chi : ∀ k : Fin 13, 0 < frodoCount k := by decide +kernel
theorem check_lo : ∀ k : Fin 17, 0 < lo k := by decide +kernel

end Frodo.Security.Gaussian
