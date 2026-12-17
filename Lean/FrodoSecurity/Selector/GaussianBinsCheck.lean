import Selector.GaussianBinsData

/-! # Exact Gaussian-bin arithmetic

We integrate the Taylor polynomials with rational coefficients and use a common
denominator. The positive and negative summands accumulate separately. This
keeps every check in natural-number arithmetic inside the kernel.
-/

namespace Frodo.Security.Gaussian.BinCheck

def step (j : Nat) := 1568 * (j + 1) * (2 * j + 3)

def den : Nat → Nat
  | 0 => 1
  | j + 1 => den j * step j

def oddProd : Nat → Nat
  | 0 => 1
  | j + 1 => oddProd j * (2 * j + 1)

def width (k j : Nat) :=
  if k = 0 then 2 else (2*k+1)^(2*j+1) - (2*k-1)^(2*j+1)

def coeff (k j : Nat) := 25^j * width k j * oddProd j

def pos (k : Nat) : Nat → Nat
  | 0 => coeff k 0
  | j + 1 => pos k j * step j + if (j+1)%2 = 0 then coeff k (j+1) else 0

def neg (k : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => neg k j * step j + if (j+1)%2 = 0 then 0 else coeff k (j+1)

def scaleLo : Nat := 172247008326154004824957
def scaleHi : Nat := 172247008326154004825232

def check (k : Nat) : Bool :=
  (lo k * (2 * den 109) + scaleLo * neg k 109 ≤ scaleLo * pos k 109) &&
  (scaleHi * pos k 110 ≤ hi k * (2 * den 110) + scaleHi * neg k 110)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checks : ∀ k : Fin 17, check k.val = true := by decide +kernel

end Frodo.Security.Gaussian.BinCheck
