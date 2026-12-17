import Selector.GaussianSeed
import Selector.GaussianIdeal

/-! # Averaging the generator before taking a decision gap

The outer public setup may be trivial, or it may be a full ideal matrix
table. In the latter case plant the challenge matrix at one random seed. -/
open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean mean_prod)
open GHS25.Selector GHS25.Selector.Shift GHS25.Selector.Shift.Frodo Finset
open scoped Classical GHS25.Selector.Shift.Frodo
namespace Frodo.Security.Gaussian
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 10000

open private mean_uniform from Selector.FigureJoint

variable {Z S V W : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype S] [Nonempty S] [Fintype V] [Fintype W] [Nonempty W]
  {D n u L m : ℕ} [NeZero u]
  (Q : W → (Z → S) → SeedRule (Fin u) Z D n)
  (A : W → (Z → S) → Z → Design (Residue D) n)
  (Gen : W → S → Design (Residue D) n) (χ : Law (Residue D))

def mixedColumn (ws : W × S) := column (Gen ws.1) ws.2

def mixedTest (ws : W × S) := seedTest (Q ws.1) (A ws.1) χ ws.2

def JointGaps (d c : ℕ) (e : ℝ) : Prop :=
  ∀ j : ℕ, j < 10 → decisionGap (mixedColumn Gen)
    (test (mixedColumn Gen) (mixedTest Q A χ) j d (c/2^21)) bin ≤ e

theorem mixed_kernel (fixed : ∀ w h z, A w h z = Gen w (h z)) (x : Fin (n+n) → ℤ) :
    kernel (mixedColumn Gen) (mixedTest Q A χ) x =
      (Law.uniform (W × (Z → S))).avg (fun wh =>
        ((Q wh.1 wh.2).experiment (A wh.1 wh.2) χ).K (fun i => (x i : Residue D))) := by
  unfold kernel mixedColumn mixedTest
  rw [← mean_uniform, ← mean_uniform, mean_prod, mean_prod]
  apply congrArg mean
  funext w
  rw [mean_uniform, mean_uniform]
  exact seed_identity (Q w) (A w) (Gen w) χ (fixed w) x

/-- The sampler identities needed to connect integer shift experiments to
the existing frequency certificate. They are discharged for Frodo-640. -/
structure Matches {v : ℝ} (F : Certificate χ v m L) (idx : Fin L → ℕ) : Prop where
  act : ∀ j ∈ F.active, idx j < 10
  direct : ∀ y, χ.mass y = ∑ i ∈ Icc (-12:ℤ) 12, if (i : Residue D) = y then frodoMass i else 0
  smooth : ∀ j y, conv χ.mass (F.shifts j).mass y = ∑ i ∈ Icc (-14:ℤ) 14,
    if (i : Residue D) = y then shifted frodoMass (idx j) false i else 0

theorem joint_selection (fixed : ∀ w h z, A w h z = Gen w (h z))
    (hu : u = 2^32) (hn : n = 640)
    (F : Certificate χ (Fintype.card (Fin u)) m L) (idx : Fin L → ℕ)
    (matching : Matches χ F idx)
    (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D m) (read v j))
    {d c : ℕ} {B l e : ℝ} (hp : profile d c B l) (he : 0 ≤ e)
    (gap : JointGaps Q A Gen χ d c e) :
    mean (fun w => mean (fun h => mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, (Q w h).choose z (fun k => response (A w h (z k.1)) (read (v k.1) k.2)) i * rate (v i))))) ≤
      factor B l e * (F.estimate n).delta := by
  subst n
  let E := fun wh : W × (Z → S) => (Q wh.1 wh.2).experiment (A wh.1 wh.2) χ
  let cost := fun (t : Tapes (Fin u) (Residue D) (640+640)) (i : Fin u) =>
    8 * ∑ j, cellRate χ (decode D m) (t (i,j))
  have units : (Fintype.card (Fin u) : ℝ) = 2^32 := by rw [Fintype.card_fin,hu]; norm_num
  have risk := risk_le (Law.uniform (W × (Z → S))) E (F.estimate 640) units (fun _ => rfl)
    (fun z : ℤ => (z : Residue D)) idx matching.act matching.direct matching.smooth
    (mixedColumn Gen) (mixedTest Q A χ) (fun ws => column_add (Gen ws.1) ws.2)
    (fun ws => seedTest_bounds (Q ws.1) (A ws.1) χ ws.2) (mixed_kernel Q A Gen χ fixed)
    hp he gap cost (fun _ _ => le_rfl)
  have answer := selected_joint_of_risk
    (fun wh : W × (Z → S) => Q wh.1 wh.2) (fun wh => A wh.1 wh.2) read rate law bound _ risk
  rw [mean_prod] at answer
  exact answer

/-- The ideal-table hypothesis can be stated on a single uniform matrix.
The simulator uses its own random table, with the challenge matrix planted. -/
theorem joint_ideal [DecidableEq S]
    (R : (S → Design (Residue D) n) → (Z → S) → SeedRule (Fin u) Z D n)
    (M : (S → Design (Residue D) n) → (Z → S) → Z → Design (Residue D) n)
    (d c : ℕ) (e : ℝ) :
    JointGaps R M id χ d c e ↔
    ∀ j : ℕ, j < 10 → decisionGap (column (D:=D) (n:=n) id)
      (test (column id) (plantMatrix (mixedTest R M χ)) j d (c/2^21)) bin ≤ e := by
  constructor <;> intro h j hj <;> specialize h j hj
  · rw [← plant_test_gap]; exact h
  · rw [← plant_test_gap] at h; exact h

end
end Frodo.Security.Gaussian
