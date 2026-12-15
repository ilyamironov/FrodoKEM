import Selector.ClassicalImplementation

/-!
# Mixtures of bounded classical lookup trees

Random choices at each branch can be sampled before running the tree.
Taking a finite product of the possible continuation tapes also keeps
the overall coin distribution independent of the public input.
-/

namespace GHS25.Selector.ClassicalAccess
open scoped Classical
open Frodo.Security.GHSFrodo.ClassicalTable (Procedure)
noncomputable section

/-- A finite random mixture of adaptive lookup trees with fixed caps. -/
def Mix {I R V : Type} {u : ℕ} (b e : ℕ) (f : (I ⊕ R → V) → Fin u → ℝ) : Prop :=
  ∃ (Ω : Type) (_inst : Fintype Ω) (μ : Seed.Law Ω) (path : Ω → Tree I R V (Fin u) b e),
    ∀ T i, Seed.E μ (fun w => (path w).choose (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      f T i

namespace Mix
open Finset

variable {I R V PK J : Type} {u b e : ℕ}

section Independent
variable [Fintype J] {Ω : J → Type} [∀ j, Fintype (Ω j)]

/-- Independent coins for a finite family of possibly different samplers. -/
private def coins (μ : ∀ j, Seed.Law (Ω j)) : Seed.Law ((j : J) → Ω j) where
  mass w := ∏ j, (μ j).mass (w j)
  nonneg w := prod_nonneg fun j _ => (μ j).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun j => (μ j).mass)]
    simp only [Shift.Law.total, prod_const_one]

private theorem marginal (μ : ∀ j, Seed.Law (Ω j)) (k : J) (g : ∀ j, Ω j → ℝ) :
    Seed.E (coins μ) (fun w => g k (w k)) = Seed.E (μ k) (g k) := by
  let h (j : J) (x : Ω j) := (μ j).mass x * (if j = k then g j x else 1)
  calc
    _ = ∑ w : (j : J) → Ω j, ∏ j, h j (w j) := by
      apply sum_congr rfl
      intro w _
      simp only [coins, h, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    _ = ∏ j, ∑ x, h j x := (Fintype.prod_sum h).symm
    _ = _ := by
      rw [prod_eq_single_of_mem k (mem_univ k)]
      · simp only [h, ite_true, Seed.E]
      · intro j _ hj
        simp only [h, ite_eq_right hj, mul_one, Shift.Law.total]

/-- Use the same coin space and same law for every member of a family.
Only the component indexed by the selected branch is used. -/
theorem bundle {f : J → (I ⊕ R → V) → Fin u → ℝ} (hf : ∀ j, Mix b e (f j)) :
    ∃ (Γ : Type) (_inst : Fintype Γ) (ν : Seed.Law Γ)
      (path : Γ → J → Tree I R V (Fin u) b e),
      ∀ T j i, Seed.E ν (fun w => (path w j).choose
        (fun a => T (.inl a)) (fun r => T (.inr r)) i) = f j T i := by
  unfold Mix at hf
  choose X inst μ t ht using hf
  let : ∀ j, Fintype (X j) := inst
  refine ⟨(j : J) → X j, inferInstance, coins μ, fun w j => t j (w j), ?_⟩
  intro T j i
  exact (marginal μ j (fun l x =>
    (t l x).choose (fun a => T (.inl a)) (fun r => T (.inr r)) i)).trans (ht j T i)

end Independent

section Calls
variable [Fintype V] {f : V → (I ⊕ R → V) → Fin u → ℝ}

/-- Branch on the answer to one adversarial lookup of either tag. -/
theorem tagged (x : I ⊕ R) (h : ∀ v, Mix b e (f v)) :
    Mix (b+1) e (fun T => f (T x) T) := by
  obtain ⟨Γ, inst, ν, path, same⟩ := bundle h
  refine ⟨Γ, inst, ν, fun w => .tagged x (path w), ?_⟩
  intro T i
  cases x with
  | inl a => simpa only [Tree.choose, Tree.run, Tree.Trace.add, Sum.elim_inl] using same T (T (.inl a)) i
  | inr r => simpa only [Tree.choose, Tree.run, Tree.Trace.add, Sum.elim_inr] using same T (T (.inr r)) i

/-- Branch on one local encryption lookup. This leaves the tagged cap unchanged. -/
theorem localEnc (r : R) (h : ∀ v, Mix b e (f v)) :
    Mix b (e+1) (fun T => f (T (.inr r)) T) := by
  obtain ⟨Γ, inst, ν, path, same⟩ := bundle h
  refine ⟨Γ, inst, ν, fun w => .localEnc r (path w), ?_⟩
  intro T i
  simpa only [Tree.choose, Tree.run, Tree.Trace.add] using same T (T (.inr r)) i

end Calls

/-- A single public implementation with randomness independent of the keys. -/
theorem procedure [Fintype PK] (f : (I ⊕ R → V) → (Fin u → PK) → Fin u → ℝ)
    (h : ∀ pk, Mix b e (fun T => f T pk)) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (proc : Procedure Ω I R V PK (Fin u) b e),
      ∀ T pk i, proc.output T pk i = f T pk i := by
  obtain ⟨Γ, inst, ν, path, same⟩ := bundle (f := fun pk T => f T pk) h
  exact ⟨Γ, inst, ⟨ν, path⟩, same⟩

end Mix
end
end GHS25.Selector.ClassicalAccess
