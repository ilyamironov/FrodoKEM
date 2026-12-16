import Selector.FigureFresh
import Selector.FigureJointCore

/-! Seeded one-column DLWE with shared setup. The distinguishing test
sees the same setup as the selector. Its input is a seed and a column
drawn with the original coefficient law or with uniform entries. -/
open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean mean_le)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo
open private buffer_law seed_law from Selector.FigureFresh

variable {H Z V : Type} [Fintype H] [Nonempty H] [Fintype Z] [Nonempty Z] [Fintype V]
    {D B n L u : ℕ} [NeZero u] {e : ℝ} {χ : Law (Residue D)}

/-- The absolute value is outside both setup averages. -/
def jointSeedGap (A : H → Z → Design (Residue D) n) (χ : Law (Residue D))
    (T : H → Z → PKE.Vec D n → ℝ) : ℝ :=
  |mean (fun h => (Law.uniform Z).avg (fun z =>
      (χ.iid (Fin n)).avg fun s => (χ.iid (Fin n)).avg fun x =>
        T h z (PKE.colFrom (A h z) s x))) -
    mean (fun h => (Law.uniform Z).avg (fun z => (Law.uniform (PKE.Vec D n)).avg (T h z)))|

private theorem mean_uniform (f : H → ℝ) : mean f = (Law.uniform H).avg f := by
  simp only [mean, Law.avg, Law.uniform, ← Finset.mul_sum, div_eq_inv_mul, mul_one]

omit [NeZero u] in
private theorem joint_eq (Q : H → SeedRule (Fin u) Z D n)
    (A : H → Z → Design (Residue D) n) (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (T : H → Z → PKE.Vec D n → ℝ) :
    jointGap (Law.uniform H) (fun h => (Q h).experiment (A h) χ) T =
      jointSeedGap A χ T := by
  have point (h : H) :
      (χ.iid (Fin (n+n))).avg (fun x =>
        (Law.uniform Z).avg fun z => T h z (response (A h z) x)) =
      (Law.uniform Z).avg (fun z => (χ.iid (Fin n)).avg fun s =>
        (χ.iid (Fin n)).avg fun x => T h z (PKE.colFrom (A h z) s x)) := by
    rw [Law.avg_comm]
    simp_rw [signed_sample χ symm, signed_response]
  simp only [jointGap, jointSeedGap, mean_uniform, SeedRule.experiment, point]

omit [NeZero u] in
/-- Change from fresh key buffers to column tapes. This comparison is
independent of the tests used to price selection. -/
theorem selected_joint_of_risk (Q : H → SeedRule (Fin u) Z D n)
    (A : H → Z → Design (Residue D) n) (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j))
    (r : ℝ) (risk : (Law.uniform H).avg (fun h =>
      ((Q h).experiment (A h) χ).risk (fun t i =>
        8 * ∑ j, cellRate χ (decode D B) (t (i,j)))) ≤ r) :
    mean (fun h => mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, (Q h).choose z (fun k => response (A h (z k.1)) (read (v k.1) k.2)) i * rate (v i)))) ≤
      r := by
  let cost := fun (t : Tapes (Fin u) (Residue D) (n+n)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D B) (t (i,j))
  rw [← mean_uniform] at risk
  apply le_trans _ risk
  apply mean_le
  intro h
  rw [Experiment.risk, seed_law]
  apply mean_le
  intro z
  apply le_trans _ (buffer_law (I:=Fin u) (χ.iid (Fin (n+n))) read law
    (fun t => ∑ i, (Q h).choose z (((Q h).experiment (A h) χ).columns z t) i * cost t i)).le
  apply mean_le
  intro v
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound (v i)) ((Q h).nonneg _ _ _)

/-- The same fresh-buffer price as the fixed-setup theorem, with gaps
for the actual joint distribution of setup and column challenge. -/
theorem selected_joint_seeded_lwe (Q : H → SeedRule (Fin u) Z D n)
    (A : H → Z → Design (Residue D) n) (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j))
    (F : Certificate χ (Fintype.card (Fin u)) B L)
    (plain : jointSeedGap A χ (fun h => ((Q h).experiment (A h) χ).test) ≤ e)
    (shifted : ∀ j ∈ F.active, jointSeedGap A χ
      (fun h => ((Q h).experiment (A h) χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    mean (fun h => mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, (Q h).choose z (fun k => response (A h (z k.1)) (read (v k.1) k.2)) i * rate (v i)))) ≤
      (1 + 2 * Fintype.card (Fin u) * e) * (F.estimate n).delta := by
  let cost := fun (t : Tapes (Fin u) (Residue D) (n+n)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D B) (t (i,j))
  have joint := fresh_joint (Law.uniform H) (fun h => (Q h).experiment (A h) χ) (F.estimate n)
    (fun _ => rfl) (fun h z => response_add (A h z))
    ((joint_eq Q A F.symm _).trans_le plain)
    (fun j hj => (joint_eq Q A F.symm _).trans_le (shifted j hj))
    cost (fun _ _ => le_rfl)
  exact selected_joint_of_risk Q A read rate law bound _ joint

end GHS25.Selector.Shift.Frodo
