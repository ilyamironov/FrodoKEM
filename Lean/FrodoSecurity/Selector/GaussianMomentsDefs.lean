import Mathlib.Algebra.Order.Field.Basic

/-! # Coefficient laws for the Gaussian column comparison -/
namespace Frodo.Security.Gaussian

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The part of a one-dimensional bin left after subtracting both signed shifts. -/
def residual (ψ : ℤ → R) (d : ℤ) (h : R) (k : ℤ) : R :=
  max (ψ k - h * (ψ (k - d) + ψ (k + d))) 0

end Frodo.Security.Gaussian
