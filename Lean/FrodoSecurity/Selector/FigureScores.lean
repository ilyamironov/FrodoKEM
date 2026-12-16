import SecurityProofs.Shared.DeferredSampling

/-! Two ways to generate keys for the same public procedure. In the
first experiment key labels can coincide. In the second each user gets
a fresh buffer, independent of the table seen by the procedure. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

variable {I R V Z PK : Type} [Fintype I] [Fintype R] [Fintype V] [Fintype Z] {u : ℕ}

theorem equal_means {X : Type} {i j : Fintype X} (f g : X → ℝ)
    (h : ∀ x, f x = g x) : @mean X i f = @mean X j g := by
  cases Subsingleton.elim i j
  rw [funext h]

def tableScore (key : Z → V → PK) (bad : V → V → ℝ)
    (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ) : ℝ :=
  mean fun T : I ⊕ R → V => mean fun k : Fin u → I => mean fun z : Fin u → Z =>
    ∑ i, f T (fun j => key (z j) (T (.inl (k j)))) i *
      mean (fun r : R => bad (T (.inl (k i))) (T (.inr r)))

def averagedVisits (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ)
    (pub : Fin u → PK) (i : Fin u) : ℝ :=
  mean fun T => f T pub i

def freshScore (key : Z → V → PK) (rate : V → ℝ)
    (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ) : ℝ :=
  mean fun z : Fin u → Z => mean fun v : Fin u → V =>
    ∑ i, averagedVisits f (fun j => key (z j) (v j)) i * rate (v i)

theorem tableScore_div (key : Z → V → PK) (bad : V → V → ℝ)
    (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ) (q : ℝ) :
    tableScore key bad (fun T pk i => f T pk i / q) = tableScore key bad f / q := by
  have commute {X : Type} [Fintype X] (h : X → ℝ) :
      mean (fun x => h x / q) = mean h / q := by
    simp only [mean, ← Finset.sum_div, div_right_comm]
  unfold tableScore
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, commute]

end
end Frodo.Security.Figure5Matching
