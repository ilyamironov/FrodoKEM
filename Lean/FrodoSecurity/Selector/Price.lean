import Selector.Frodo
import Selector.PublicLaw

/-!
# From the one-column LWE tests to the shared-table selector

The score in this conclusion uses the same table for key generation,
coherent public queries and the empirical encryption failure probability.
The cap qXOF controls all key-tag accesses through the prefix schedule.
-/

open Frodo.Algebraic
namespace GHS25.Selector.SeedPrefix
open Shift.Frodo
noncomputable section

/-- The seed-collision and hidden-key contributions use B, the upper
bound on the fresh expected maximum. The gap e applies only to δstar. -/
def price (u keySeeds encryptionSeeds qXOF : ℕ) (B δ₁ e δstar : ℝ) : ℝ :=
  (1 + 2 * (u : ℝ) * e) * δstar +
    B * ((u : ℝ) * ((u : ℝ) - 1) / 2 / keySeeds +
      4 * (qXOF : ℝ)^2 * u / keySeeds) +
    Real.sqrt ((u : ℝ) * δ₁ / encryptionSeeds)

variable {Ω I R V H : Type} [Fintype Ω] [Fintype I] [Nonempty I]
    [Fintype R] [Nonempty R] [Fintype V] [Fintype H] [Nonempty V]
    {qXOF u d n bits grid : ℕ} [NeZero u] {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

/-- The two LWE test families concern the original single-column law.
The probability of selecting a user may depend on its full public key. -/
theorem selectedRate_bound (M : Model Ω (Fin u) I R V H qXOF B δ₁)
    (Q : Rule (Fin u) d n) (F : Certificate χ (Fintype.card (Fin u)) bits grid)
    (law : Public M (Q.experiment χ) (p χ bits))
    (plain : columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active,
      columnGap χ ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    actualRate M ≤ price u (Fintype.card I) (Fintype.card R) qXOF B δ₁ e (F.estimate n).delta := by
  have base := law.reference_eq.trans_le (selected_rate_lwe Q F plain shifted)
  have bound := (transfer M).trans (add_le_add (add_le_add base le_rfl) le_rfl)
  simpa only [price, Fintype.card_fin] using bound

end
end GHS25.Selector.SeedPrefix
