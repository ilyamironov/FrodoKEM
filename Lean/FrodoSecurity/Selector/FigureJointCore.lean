import Selector.Analysis

/-! A shared public setup can randomize both the design map and the
selection rule. Average the conditional acceptance kernel first so that
only the joint decision gaps enter the moment estimate. -/
noncomputable section
namespace GHS25.Selector
open Shift Shift.Law
open scoped Classical

variable {H X J I M Y : Type} [Fintype H] [Fintype X] [Fintype J] [Fintype I] [Fintype M]
  [Fintype Y] [Nonempty I] [Nonempty M] [DecidableEq I] [DecidableEq J]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}
  (μ : Law H) (E : H → Experiment I (Fin 8) M (Fin N → X) Y)
  {χ : Law X} {h : (Fin N → X) → ℝ} {e : ℝ}

/-- The setup is sampled once, before the one-column inputs. -/
def jointGap (T : H → M → Y → ℝ) : ℝ :=
  |μ.avg (fun a => (E a).χ.avg fun x => (uniform M).avg fun z => T a z ((E a).φ z x)) -
   μ.avg (fun a => (uniform M).avg fun z => (uniform Y).avg (T a z))|

private theorem shifted_joint (D : Law X)
    (law : ∀ a, (E a).χ = χ.iid (Fin N))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d)
    (plain : jointGap μ E (fun a => (E a).test) ≤ e)
    (shifted : jointGap μ E (fun a => (E a).shiftedTest (D.iid (Fin N))) ≤ e) :
    (∑ z, (∏ i, conv χ.mass D.mass (z i)) * μ.avg (fun a => (E a).K z)) ≤
      1 / (Fintype.card I : ℝ) + 2 * e := by
  have lo := (abs_le.mp plain).1
  have hi := (abs_le.mp shifted).2
  have ordinary : μ.avg (fun a => (E a).χ.avg (E a).K) ≤ 1 / (Fintype.card I : ℝ) :=
    (μ.avg_mono fun a => (E a).ordinary_le).trans_eq (μ.avg_const _)
  have shifted_real (a : H) :
      (E a).χ.avg (fun x => (uniform M).avg (fun z =>
        (E a).shiftedTest (D.iid (Fin N)) z ((E a).φ z x))) =
      ∑ z, (∏ i, conv χ.mass D.mass (z i)) * (E a).K z := by
    rw [(E a).shifted_real _ (additive a)]
    apply Finset.sum_congr rfl
    intro z _
    rw [law a]
    exact congrArg (fun b => b * (E a).K z) (conv_product χ.mass D.mass z)
  simp only [shifted_real, Experiment.shifted_uniform, avg_sum, ← mul_avg] at hi
  change -e ≤ μ.avg (fun a => (E a).χ.avg (E a).K) -
    μ.avg (fun a => (uniform M).avg fun z => (uniform Y).avg ((E a).test z)) at lo
  linarith only [ordinary,lo,hi]

/-- The joint experiment requires no per-setup bound on either family
of tests. All eight columns for every user share the same setup. -/
theorem fresh_joint (F : Estimate J χ (Fintype.card I) h)
    (law : ∀ a, (E a).χ = χ.iid (Fin N))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d)
    (plain : jointGap μ E (fun a => (E a).test) ≤ e)
    (shifted : ∀ j ∈ F.active, jointGap μ E
      (fun a => (E a).shiftedTest ((F.shifts j).iid (Fin N))) ≤ e)
    (p : Tapes I X N → I → ℝ) (hp : ∀ t i, p t i ≤ 8 * ∑ c, h (t (i,c))) :
    μ.avg (fun a => (E a).risk p) ≤ (1 + 2 * Fintype.card I * e) * F.delta := by
  have hu : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have he : 0 ≤ e := (abs_nonneg _).trans plain
  let K := fun x => μ.avg (fun a => (E a).K x)
  have hb (x) : 0 ≤ K x ∧ K x ≤ 1 := μ.avg_bounds fun a => (E a).K_bounds x
  have agg := Frequency.aggregate (ρ := fun j => conv χ.mass (F.shifts j).mass)
    F.active χ.nonneg F.cpos F.mpos (fun x => (hb x).1) (fun x => (hb x).2)
    F.env hu he F.order (fun j _ => conv_nonneg χ (F.shifts j))
    (fun j hj => conv_pos χ (F.shifts j) (F.positive j hj)) F.Upos F.npos
    (fun j hj => shifted_joint μ E (F.shifts j) law additive plain (shifted j hj))
    F.moment F.root
  apply (μ.avg_mono fun a => (E a).risk_le χ (law a) h p hp).trans
  simp only [← mul_avg, avg_sum, ← avg_mul]
  exact (mul_le_mul_of_nonneg_left agg (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    (mul_left_comm _ _ _)

end GHS25.Selector
