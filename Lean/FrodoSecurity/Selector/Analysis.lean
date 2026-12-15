import Selector.Column
import Selector.Frequency
import Selector.Seed
import Selector.Search

/-!
# From the two LWE tests to the selected rate

The gaps in this file are differences of acceptance probabilities. The
shifted tests take the *same* LWE input distribution as the unshifted test.
Only the distinguisher changes. All other work of the simulation is part of
its acceptance kernel. No public-key factor is charged per frequency.
-/

noncomputable section
namespace GHS25.Selector
open Shift
open scoped Classical
variable {X J I M Y : Type} [Fintype X] [Fintype J] [Fintype I] [Fintype M]
  [Fintype Y] [Nonempty I] [Nonempty M] [DecidableEq I] [DecidableEq J]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

/-- A finite envelope and one-dimensional moment certificates.
For Frodo, the number of coordinates N here is twice the dimension. -/
structure Estimate (J : Type) [Fintype J] (χ : Law X) (u : ℝ)
    (h : (Fin N → X) → ℝ) where
  active : Finset J
  coeff : J → ℝ
  mark : J → X → ℝ
  shifts : J → Law X
  α : ℕ
  U : J → ℝ
  norm : J → ℝ
  positive : ∀ j ∈ active, 0 < (shifts j).mass 0
  order : 1 ≤ α
  cpos : ∀ j, 0 ≤ coeff j
  mpos : ∀ j x, 0 ≤ mark j x
  env : ∀ x, h x ≤ ∑ j, coeff j * ∏ i, mark j (x i)
  Upos : ∀ j ∈ active, 0 < U j
  npos : ∀ j ∈ active, 0 ≤ norm j
  root : ∀ j ∈ active, u ≤ U j ^ α
  moment : ∀ j ∈ active, let ρ := conv χ.mass (shifts j).mass
                         (∑ x, ρ x * (χ.mass x * mark j x / ρ x) ^ α) ≤ norm j ^ α

variable {χ : Law X} {h : (Fin N → X) → ℝ} {u : ℝ}

def Estimate.delta (F : Estimate J χ u h) : ℝ :=
  64 * Frequency.bound N F.active χ.mass F.coeff F.mark F.U F.norm u

theorem Estimate.delta_nonneg (F : Estimate J χ u h) (hu : 0 ≤ u) : 0 ≤ F.delta :=
  mul_nonneg (by norm_num) (Frequency.bound_nonneg N F.active χ.nonneg F.cpos F.mpos
    hu F.Upos F.npos)

abbrev Tapes (I X : Type) (N : ℕ) := I × Fin 8 → Fin N → X

/-- Explicit premises about a *public simulation* and the tests built from it.
In particular this carries no assumption on the selection probabilities
under the shifted key laws. -/
structure Tests (E : Experiment I (Fin 8) M (Fin N → X) Y)
    (F : Estimate J χ (Fintype.card I) h) (e : ℝ) : Prop where
  law : E.χ = χ.iid (Fin N)
  additive : ∀ a x d, E.φ a (x+d) = E.φ a x + E.φ a d
  plain : E.gap E.test ≤ e
  shifted : ∀ j ∈ F.active, E.gap (E.shiftedTest ((F.shifts j).iid (Fin N))) ≤ e

variable {E : Experiment I (Fin 8) M (Fin N → X) Y}
  {F : Estimate J χ (Fintype.card I) h} {e : ℝ}

omit [DecidableEq J] in
theorem Tests.nonneg (T : Tests E F e) : 0 ≤ e := (abs_nonneg _).trans T.plain

/-- The fresh rate including all eight rows and eight columns. -/
theorem fresh (T : Tests E F e) (p : Tapes I X N → I → ℝ)
    (hp : ∀ t i, p t i ≤ 8 * ∑ c, h (t (i,c))) :
    E.risk p ≤ (1 + 2 * Fintype.card I * e) * F.delta := by
  have hu : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have agg := Frequency.aggregate (ρ := fun j => conv χ.mass (F.shifts j).mass)
    F.active χ.nonneg F.cpos F.mpos (fun x => (E.K_bounds x).1) (fun x => (E.K_bounds x).2)
    F.env hu T.nonneg F.order (fun j _ => conv_nonneg χ (F.shifts j))
    (fun j hj => conv_pos χ (F.shifts j) (F.positive j hj)) F.Upos F.npos
    (fun j hj => E.shifted_iid_le χ (F.shifts j) T.law T.additive T.plain (T.shifted j hj))
    F.moment F.root
  refine (E.risk_le χ T.law h p hp).trans ?_
  exact (mul_le_mul_of_nonneg_left agg (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    (mul_left_comm _ _ _)

omit [Fintype Y] [Nonempty I] [AddCommGroup X] [AddCommGroup Y] in
/-- A coupling can be proved on the *joint public selection law*. This
lemma moves any reward on (key tapes, user) along that coupling. -/
theorem align {Ω : Type} [Fintype Ω] (μ : Law Ω) (keys : Ω → Tapes I X N)
    (select : Ω → I → ℝ) (p : Tapes I X N → I → ℝ)
    (joint : ∀ t i, (∑ w, μ.mass w * (if keys w = t then select w i else 0)) =
        (E.χ.iid (I × Fin 8)).mass t * ((Law.uniform M).iid I).avg
          (fun A => E.choose A (E.columns A t) i)) :
    μ.avg (fun w => ∑ i, select w i * p (keys w) i) = E.risk p := by
  calc
    _ = ∑ t, ∑ i, (∑ w, μ.mass w * (if keys w = t then select w i else 0)) * p t i := by
      simp only [Law.avg, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Tapes I X N)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (γ := Tapes I X N)]
      apply Finset.sum_congr rfl
      intro w _
      simp [mul_assoc]
    _ = _ := by
      simp_rw [joint]
      unfold Experiment.risk
      rw [Law.avg_comm]
      simp only [Law.avg, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun A _ => by ring

end GHS25.Selector
