import Selector.ClassicalPath

/-!
# A classical selector with shared ideal expansion

The independent coins may include the public matrices. For fixed coins and
key tapes, a path certificate covers all table dependence of the output.
Neither the key labels nor an uncounted table argument are given to the
path. A public output identity connects the model to the CCA game.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical
open Seed
open Shift.Law (uniform)
noncomputable section

/-- The failure experiment and its two fresh-tape bounds. -/
structure Noise (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (B δ₁ : ℝ) where
  p : V → ℝ
  failure : V → V → ℝ
  binary : ∀ v t, failure v t = 0 ∨ failure v t = 1
  rate : ∀ v, E (uniform V) (failure v) = p v
  single : E (uniform V) p ≤ δ₁
  m : (U → V) → ℝ
  mpos : ∀ v, 0 ≤ m v
  rates : ∀ v i, 0 ≤ p (v i) ∧ p (v i) ≤ m v
  maximum : E (uniform (U → V)) m ≤ B

/-- The key and encryption read budgets apply on every path. -/
structure Model (Ω U I R V : Type) [Fintype Ω] [Fintype U] [Fintype V] [Nonempty V]
    (qXOF L : ℕ) (B δ₁ : ℝ) extends Noise U V B δ₁ where
  μ : Seed.Law Ω
  fit : U ↪ I
  choose : Ω → (U → V) → (I → V) → (R → V) → U → ℝ
  valid : ∀ w v T D, IsSelection (choose w v T D)
  reads : ∀ w v, Reads (choose w v) qXOF L

variable {Ω U I R V : Type} [Fintype Ω] [Fintype U] [Fintype I] [Fintype R]
    [Fintype V] [Nonempty V] {qXOF L : ℕ} {B δ₁ : ℝ}
    (M : Model Ω U I R V qXOF L B δ₁)

/-- The labels are drawn with replacement. The selector sees the same
tables from which the key and encryption tapes are obtained. -/
def actualRate [Nonempty I] : ℝ :=
  E (labels U I) fun k =>
    E (uniform (I → V)) fun T =>
      E M.μ fun w =>
        E ((uniform V).iid R) fun D =>
          select (M.choose w (T ∘ k) T D) (fun i => empirical (fun r => M.failure (T (k i)) (D r)))

/-- Fresh key and encryption tapes independent of the persistent table. -/
def referenceRate : ℝ :=
  E (uniform (I → V)) fun T =>
    E (uniform (U → V)) fun v =>
      E M.μ fun w =>
        E ((uniform V).iid R) fun D =>
          select (M.choose w v T D) (fun i => M.p (v i))

def correction (u I R qXOF L : ℕ) (B δ₁ : ℝ) : ℝ :=
  B * ((u : ℝ) * ((u : ℝ) - 1) / 2 / I + (qXOF : ℝ) * u / I) +
    min (Real.sqrt ((u : ℝ) * δ₁ / R)) ((L : ℝ) * u * δ₁ / R)

def price (u I R qXOF L : ℕ) (B δ₁ e δstar : ℝ) : ℝ :=
  (1 + 2 * (u : ℝ) * e) * δstar + correction u I R qXOF L B δ₁

end
end GHS25.Selector.ClassicalAccess
