import Selector.Actual
import Selector.CCA
import Selector.Scale
import Selector.Logical

/-! # The public selector in the shared-table GHS25 game -/
namespace Frodo.Security.GHSFrodo
open GHS25.Selector
open Frodo.Algebraic PKE QuantumPuncture.Rewind GHS5
open DeferredSampling (mean)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
set_option pp.maxSteps 450

variable {d n u c : ℕ} [NeZero u] [NeZero c] {W I M R S K Z : Type}
  [Fintype W] [Nonempty W] [Fintype I] [Nonempty I] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
  [Fintype Z] [Nonempty Z] [LinearOrder (Design d n × M × S)]

variable {Ω H : Type} [Fintype Ω] [Fintype H] {bits grid : ℕ}
  {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

/-- An end-to-end bound for the averaged absolute per-table CCA bias.
The selector hypotheses are about the circuit, the public law, the
sampler, single-user and maximum rates and ordinary LWE tests. There
is no hypothesis on the selected rate or the compiled query counts.
The selector prefix runs once. The unamplified monitor traverses the
simulation twice, with a phase change between the traversals. -/
theorem seeded_selector_bound (sample : W → Residue d)
    (encode : M → Mat d 8 8) (decode : Mat d 8 8 → M)
    (A : Table W I R n → GHS5.Adversary u c (Design d n) M R (Body d n) S K Z)
    (g h D : ℕ) (cap : ∀ T, (A T).Bounded g h D)
    (fit : u*c ≤ Fintype.card M * Fintype.card S) (large : 4 ≤ Fintype.card R)
    (p : ℝ) (bound : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (z : R) (qXOF : ℕ)
    (model : SeedPrefix.Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (actual : SeedPrefix.Actual model sample encode decode A z g)
    (Q : Shift.Frodo.Rule (Fin u) d n)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (law : SeedPrefix.Public model (Q.experiment χ) (Shift.Frodo.p χ bits))
    (plain : Shift.Frodo.columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, Shift.Frodo.columnGap χ
      ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let δ := SeedPrefix.price u (Fintype.card I) (Fintype.card R) qXOF B δ₁ e
      (F.estimate n).delta
    let P := fun T : Table W I R n => shortScheme sample encode decode T
    let keys := fun T : Table W I R n => shortKeys sample T u
    let ε : ℝ := 1 / Fintype.card R
    let ps := familySchedule A g h D
    let E := fun T => Compile.online (P T).enc (A T).screen.toCPA ps
    ∀ (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2)
      (_ : CountedMonitor (fun T => (P T).enc) E (2*qXOF) (2*g)) (amp : Bool),
      mean (fun T => cca (P T) (keys T) z (A T) false) ≤
        seedPrice sample encode (fun T => (P T).enc) E (g+h+D) L pos amp (2*(qXOF + 2*g)) +
        failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) +
        ((u.choose 2 : ℝ) / Fintype.card (Mat d n n)) / 2 +
        (u * ((Fintype.card R).choose 2 : ℝ) * p^(8*(n+8))) / 2 := by
  intro δ P keys ε ps E L pos size source amp
  have rate := actual.rate_eq.trans_le
    (SeedPrefix.selectedRate_bound model Q F law plain shifted)
  exact seeded_selected_cca_to_lwe sample encode decode A g h D cap fit large p bound
    z δ rate L pos size (2*(qXOF + 2*g)) (onePass_of_two_traversals source) amp

end
end Frodo.Security.GHSFrodo
