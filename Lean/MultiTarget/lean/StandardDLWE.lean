import Selector.ColumnFresh
import Selector.FigureSeeded
import Selector.Seed

/-!
# Public-key selection from standard normal-form DLWE

A public matrix random oracle is sampled independently of the seed map.
A single uniform-matrix challenge is installed before any use of that oracle.
The acceptance kernel can depend on the entire resulting table. Repeated
matrix seeds require no exclusion or conditioning.

This is a distributional reduction. It does not assign gate costs to the
distinguisher or instantiate the random oracle with a fixed primitive.
-/

open Frodo.Algebraic Frodo.Security
noncomputable section
namespace GHS25.Selector.Shift.Frodo
open Law
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {H S Z M X Y : Type} [Fintype H] [Fintype S] [DecidableEq S]
  [Fintype Z] [Nonempty Z] [Fintype M] [Nonempty M] [Fintype X]
  (μ : Law H) (h : H → Z → S)

/-- The auxiliary setup and the public matrix random oracle are independent. -/
def matrixSetup (μ : Law H) (S M : Type) [Fintype S] [DecidableEq S]
    [Fintype M] [Nonempty M] : Law (H × (S → M)) :=
  Seed.joint μ ((uniform M).iid S)

/-- The distinguisher receives only the challenge matrix and response.
It supplies the auxiliary setup, master seed and the remaining oracle entries. -/
def plant (T : H × (S → M) → Z → Y → ℝ) (A : M) (y : Y) : ℝ :=
  μ.avg fun a => (uniform Z).avg fun z => ((uniform M).iid S).avg fun G =>
    T (a, Function.update G (h a z) A) z y

theorem plant_bounds (T : H × (S → M) → Z → Y → ℝ)
    (valid : ∀ w z y, 0 ≤ T w z y ∧ T w z y ≤ 1) (A : M) (y : Y) :
    0 ≤ plant μ h T A y ∧ plant μ h T A y ≤ 1 :=
  avg_bounds _ fun _ => avg_bounds _ fun _ => avg_bounds _ fun _ => valid _ _ _

/-- Branch-by-branch equality, including cases where the target address
has a nonuniform distribution or the map h is constant. -/
theorem plant_branch (T : H × (S → M) → Z → Y → ℝ)
    (r : Law X) (f : M → X → Y) :
    (matrixSetup μ S M).avg (fun w => (uniform Z).avg fun z =>
      r.avg fun x => T w z (f (w.2 (h w.1 z)) x)) =
    (uniform M).avg (fun A => r.avg fun x => plant μ h T A (f A x)) := by
  have setup (g : H × (S → M) → ℝ) :
      (matrixSetup μ S M).avg g =
        μ.avg fun a => ((uniform M).iid S).avg fun G => g (a,G) :=
    Seed.joint_avg _ _ _
  have point (a : H) (z : Z) :
      ((uniform M).iid S).avg (fun G => r.avg fun x => T (a,G) z (f (G (h a z)) x)) =
        (uniform M).avg fun A => ((uniform M).iid S).avg fun G =>
          r.avg fun x => T (a, Function.update G (h a z) A) z (f A x) := by
    rw [← (uniform M).resample (h a z)]
    simp only [Function.update_self]
  rw [setup]
  simp_rw [avg_comm ((uniform M).iid S) (uniform Z), point,
    avg_comm (uniform Z) (uniform M), avg_comm μ (uniform M),
    avg_comm ((uniform M).iid S) r, avg_comm (uniform Z) r, avg_comm μ r]
  rfl

variable {D n u B L : ℕ} {χ : Law (Residue D)}
  (Q : H × (S → Design (Residue D) n) → SeedRule (Fin u) Z D n)
local notation "MatN" => Design (Residue D) n
local notation "experiments" =>
  (fun w : H × (S → MatN) => SeedRule.experiment (Q w) (fun z => Prod.snd w (h (Prod.fst w) z)) χ)

/-- The gap after averaging over setup and master seed is exactly the
absolute advantage of one normal-form DLWE distinguisher (FrodoKEM,
Definition 14, n samples). The positive-secret convention is preserved. -/
theorem jointGap_eq_columnGap (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (T : H × (S → MatN) → Z → PKE.Vec D n → ℝ) :
    jointGap (matrixSetup μ S MatN) experiments T = columnGap χ (plant μ h T) := by
  have real := plant_branch μ h T (χ.iid (Fin (n+n))) response
  have flat := plant_branch μ h T (uniform (PKE.Vec D n)) (fun _ y => y)
  unfold jointGap columnGap
  simp only [SeedRule.experiment]
  simp_rw [avg_comm (χ.iid (Fin (n+n))) (uniform Z), real, flat,
    signed_sample χ symm, signed_response]

variable [NeZero u] (F : Certificate χ (Fintype.card (Fin u)) B L)
local notation "mixTest" => contrast experiments (Certificate.shifts F) (Estimate.mix (Certificate.estimate F n))

/-- The single randomized distinguisher uses the frequency mixture from
the certificate and receives no seed or auxiliary information. -/
def nfDistinguisher (A : MatN) (y : PKE.Vec D n) : ℝ :=
  plant μ h mixTest A y

theorem nfDistinguisher_bounds (A : MatN) (y : PKE.Vec D n) :
    0 ≤ nfDistinguisher μ h Q F A y ∧ nfDistinguisher μ h Q F A y ≤ 1 := by
  have hu : (0:ℝ) < Fintype.card (Fin u) := by exact_mod_cast Fintype.card_pos
  exact plant_bounds μ h mixTest (contrast_bounds _ _ _
    ((F.estimate n).mix_nn hu) ((F.estimate n).mix_sum hu)) A y

/-- Fresh-noise selection under a shared matrix random oracle. Only the
standard uniform-matrix column gap enters the bound. -/
theorem selected_rate_nfDLWE :
    (matrixSetup μ S MatN).avg (fun w => (experiments w).risk (p χ B)) ≤
      (1 + 2 * Fintype.card (Fin u) * columnGap χ (nfDistinguisher μ h Q F)) *
        (F.estimate n).delta := by
  have main := fresh_contrast (matrixSetup μ S MatN) experiments (F.estimate n)
    (fun _ => rfl) (fun w z => response_add (w.2 (h w.1 z))) (p χ B) (p_row χ B)
  rw [jointGap_eq_columnGap μ h Q F.symm] at main
  exact main

end GHS25.Selector.Shift.Frodo
end

#print axioms GHS25.Selector.Shift.Frodo.jointGap_eq_columnGap
#print axioms GHS25.Selector.Shift.Frodo.nfDistinguisher_bounds
#print axioms GHS25.Selector.Shift.Frodo.selected_rate_nfDLWE
