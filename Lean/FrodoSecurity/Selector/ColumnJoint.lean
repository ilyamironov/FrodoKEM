import Selector.ColumnFresh
import Selector.ColumnSeed

/-! A single ordinary seeded column suffices. The reduction's extra
randomness includes the unobserved master seed and the remaining entries
of its random map. The planted column is drawn with unmodified noise. -/
open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo
open private joint_eq from Selector.FigureJoint

variable {Z S V : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype S] [Nonempty S] [Fintype V]
  {D B n L u : ℕ} [NeZero u] {χ : Law (Residue D)}
  (Q : (Z → S) → SeedRule (Fin u) Z D n)
  (A : (Z → S) → Z → Design (Residue D) n)
  (F : Certificate χ (Fintype.card (Fin u)) B L)

/-- One public-seed test. Both the mixing weights and the choice of
frequencies are fixed before the column is drawn. -/
def seededContrast : S → PKE.Vec D n → ℝ :=
  publicSeedTest (contrast (fun h => (Q h).experiment (A h) χ)
    F.shifts (F.estimate n).mix)

theorem seededContrast_bounds (a : S) (y : PKE.Vec D n) :
    0 ≤ seededContrast Q A F a y ∧ seededContrast Q A F a y ≤ 1 := by
  have hu : 0 < (Fintype.card (Fin u) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact publicSeedTest_bounds _ (contrast_bounds _ _ _
    ((F.estimate n).mix_nn hu) ((F.estimate n).mix_sum hu)) a y

theorem selected_one_column (Gen : S → Design (Residue D) n)
    (fixed : ∀ h z, A h z = Gen (h z))
    (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j)) :
    mean (fun h => mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, (Q h).choose z (fun k => response (A h (z k.1)) (read (v k.1) k.2)) i * rate (v i)))) ≤
      (1 + 2 * Fintype.card (Fin u) * seedColumnGap Gen χ (seededContrast Q A F)) *
        (F.estimate n).delta := by
  let cost := fun (t : Tapes (Fin u) (Residue D) (n+n)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D B) (t (i,j))
  have joint := fresh_contrast (Law.uniform (Z → S)) (fun h => (Q h).experiment (A h) χ)
    (F.estimate n) (fun _ => rfl) (fun h z => response_add (A h z)) cost (fun _ _ => le_rfl)
  rw [joint_eq Q A F.symm, jointSeedGap_eq_seedColumnGap A Gen fixed] at joint
  exact selected_joint_of_risk Q A read rate law bound _ joint

end GHS25.Selector.Shift.Frodo
