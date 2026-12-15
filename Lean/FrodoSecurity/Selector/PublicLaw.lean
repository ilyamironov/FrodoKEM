import Selector.Analysis
import Selector.SeedPrefix

/-!
# The public-key selection law

One raw key row decodes to all eight sampled secret/error columns.
The only law to certify for the sampler is its distribution on one such
row. Independence across users follows from the independent padded tapes.
The public circuit is checked on each fixed key vector and reported index
after averaging the independent table and auxiliary tapes. No assumption
is made about the score or its correlation with the secret key.
-/
namespace GHS25.Selector.SeedPrefix
open Shift
open Shift.Law (avg iid uniform)
open Finset
open scoped Classical
noncomputable section

variable {Ω U I R V H : Type} [Fintype Ω] [Fintype U] [Fintype I]
    [Fintype R] [Fintype V] [Fintype H] [Nonempty V]
    {qXOF : ℕ} {B δ₁ : ℝ} (M : Model Ω U I R V H qXOF B δ₁)

/-- The same auxiliary table is used for the entire public circuit. -/
def mass (v : U → V) (i : U) : ℝ :=
  (uniform (I → V)).avg fun T =>
    M.μ.avg fun w =>
      ((uniform V).iid R).avg fun D => choose M w v T D i

variable {X P Y : Type} [Fintype X] [Fintype P] [Nonempty P] {N : ℕ}

def tapes (keyRow : V → Fin 8 → Fin N → X) (v : U → V) : Tapes U X N :=
  fun j => keyRow (v j.1) j.2

variable [DecidableEq U]

/-- Factorization of the public circuit through only the matrix and public
column vector. The rows and rates conditions are independent of selection. -/
structure Public (E : Experiment U (Fin 8) P (Fin N → X) Y)
    (p : Tapes U X N → U → ℝ) where
  keyRow : V → Fin 8 → Fin N → X
  rows : ∀ row, (uniform V).avg (fun v => if keyRow v = row then 1 else 0) =
    ∏ c, E.χ.mass (row c)
  publicLaw : ∀ v i, mass M v i = ((uniform P).iid U).avg
    (fun A => E.choose A (E.columns A (tapes keyRow v)) i)
  rates : ∀ v i, M.p (v i) = p (tapes keyRow v) i

variable {M} {E : Experiment U (Fin 8) P (Fin N → X) Y}
  {p : Tapes U X N → U → ℝ}

/-- The joint law of all key columns follows from just the one-user law. -/
theorem Public.fiber (h : Public M E p) (t : Tapes U X N) :
    ((uniform V).iid U).avg (fun v => if tapes h.keyRow v = t then 1 else 0) =
      (E.χ.iid (U × Fin 8)).mass t := by
  have iff (v : U → V) :
      (if tapes h.keyRow v = t then (1 : ℝ) else 0) =
        ∏ i, if h.keyRow (v i) = (fun c => t (i,c)) then (1 : ℝ) else 0 := by
    by_cases hv : tapes h.keyRow v = t
    · rw [ite_eq_left hv]
      symm
      apply prod_eq_one
      intro i _
      apply ite_eq_left
      exact funext fun c => congrFun hv (i,c)
    · rw [ite_eq_right hv]
      symm
      have hn : ∃ i, h.keyRow (v i) ≠ (fun c => t (i,c)) := by
        by_contra! hn
        exact hv (funext fun j => congrFun (hn j.1) j.2)
      obtain ⟨i, hi⟩ := hn
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [Law.avg, Law.iid, iff, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => (uniform V).mass v *
    (if h.keyRow v = (fun c => t (i,c)) then (1 : ℝ) else 0)), Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => h.rows (fun c => t (i,c))

theorem Public.joint (h : Public M E p) (t : Tapes U X N) (i : U) :
    (∑ v, ((uniform V).iid U).mass v * (if tapes h.keyRow v = t then mass M v i else 0)) =
      (E.χ.iid (U × Fin 8)).mass t *
        ((uniform P).iid U).avg (fun A => E.choose A (E.columns A t) i) := by
  rw [← h.fiber t, Law.avg_mul]
  apply sum_congr rfl
  intro v _
  by_cases hv : tapes h.keyRow v = t <;> simp [hv, h.publicLaw]

private theorem prescribed :
    referenceRate M = ((uniform V).iid U).avg
      (fun v => ∑ i, mass M v i * M.p (v i)) := by
  have h0 : (inferInstance : DecidableEq U) = Classical.typeDecidableEq U :=
    Subsingleton.elim _ _
  cases h0
  have hdist : (uniform (U → V)) = (uniform V).iid U := by
    have hm : ((uniform V).iid U).mass = (uniform (U → V)).mass := by
      funext v
      simp only [Law.iid, uniform, prod_const, card_univ, Fintype.card_fun,
        Nat.cast_pow, one_div_pow]
    cases he : (uniform V).iid U
    cases hu : uniform (U → V)
    rw [he, hu] at hm
    simp only at hm
    congr
    exact hm.symm
  unfold referenceRate
  rw [hdist, Seed.E_swap]
  apply congrArg (((uniform V).iid U).avg)
  funext v
  unfold mass
  simp only [Seed.E_sum, Seed.select, Seed.E_mul]
  rfl

theorem Public.reference_eq (h : Public M E p) : referenceRate M = E.risk p := by
  rw [prescribed]
  simp_rw [h.rates]
  exact align _ (tapes h.keyRow) (mass M) p h.joint

end
end GHS25.Selector.SeedPrefix
