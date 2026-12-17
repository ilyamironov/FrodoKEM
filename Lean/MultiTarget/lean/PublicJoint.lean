import PublicSigned
import PublicAverage

/-!
The two CCA and CPA experiments now share the sampled matrix setup.
Each mode has one signed CPA difference over the whole setup law.
Neither the CPA multiplier nor the failure term is averaged over
separately optimized adversaries.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {X : Type} [Fintype X] (μ : Law X)

private theorem avgFailure (Q d : ℕ) (ε τ : ℝ)
    (r : X → ℝ) (nn : ∀ x, 0 ≤ r x) {δ : ℝ} (hr : μ.avg r ≤ δ) :
    μ.avg (fun x => GHS5.failurePrice Q d (r x) ε τ) ≤ GHS5.failurePrice Q d δ ε τ := by
  unfold GHS5.failurePrice
  simp only [← mul_assoc]
  exact publicAvgPrice μ r (by positivity) (by positivity) nn hr

/-- Equation (3), with the duplicate-key probability taken over the
same public setup as the three experiments. -/
def publicLoss (p : Profile) (base : X → Ietf.Primitives) (u c Q d L : ℕ)
    (hL : 1 ≤ L) (δ : ℝ) (P : Public.Mode → ℝ) : ℝ :=
  let ε := spreadCap p
  (μ.avg (fun x => duplicateKeyMass p (base x) u) +
    (u.choose 2 : ℝ)/Fintype.card (Field p) + 1/(2:ℝ)^exceptionBits p) +
  2 * (GHS5.failurePrice Q d δ ε (GHS5.tau u c (Salt p)) +
    GHS5.jointPrice ε Q d (GHS5.tau u c (Salt p)) + overhead p u c Q) +
  Transport.price u c (Field p) (Salt p) (Q+d) L hL P

private theorem joint_loss (p : Profile) (base : X → Ietf.Primitives) (u c Q d L : ℕ)
    (hL : 1 ≤ L) (s r : X → ℝ) (P : X → Public.Mode → ℝ) {δ : ℝ}
    (nn : ∀ x, 0 ≤ r x) (hr : μ.avg r ≤ δ)
    (step : ∀ x, |s x| ≤ Bits640.full p (base x) u c Q d L hL (r x) (P x)) :
    |μ.avg s| ≤ publicLoss μ p base u c Q d L hL δ
      (fun m => |μ.avg (fun x => P x m)|) := by
  let ε := spreadCap p
  let τ := GHS5.tau u c (Salt p)
  let e := fun x =>
    (duplicateKeyMass p (base x) u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
      1/(2:ℝ)^exceptionBits p) +
    2 * (GHS5.failurePrice Q d (r x) ε τ + GHS5.jointPrice ε Q d τ + overhead p u c Q)
  let t : ℝ := ((Q+d:ℕ):ℝ)
  let a := Public.tau (GHS5.Slot u c) (Salt p)
  let M : ℝ := Fintype.card (Field p)
  have main := publicAvgBoth μ s e (fun x => P x .once) (fun x => P x (.amplified L hL))
    (a:=2*t) (b:=4) (g₁:=32*t^2*a/M) (g₂:=64*((4*(L:ℝ)^2-1)/3)*t*a/M)
    (by unfold t; positivity) (by norm_num) step
  apply main.trans
  unfold publicLoss
  refine add_le_add ?_ le_rfl
  unfold e
  rw [publicAvgAdd,publicAvgAdd,publicAvgAdd,Law.avg_const,Law.avg_const,
    ← Law.mul_avg,publicAvgAdd,publicAvgAdd,Law.avg_const,Law.avg_const]
  have first := avgFailure μ Q d ε τ r nn hr
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add first le_rfl) le_rfl) (by norm_num))

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : X → Ietf.Primitives)
    (A : X → Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)

/-- A single challenge bit in the CCA game with a sampled public setup. -/
def publicJointAdv : ℝ :=
  |μ.avg (fun x => publicSource (base x) (A x) c true -
    publicSource (base x) (A x) c false)|

/-- A single left-or-right bit for the same public setup distribution. -/
def publicJointCPA (m : Public.Mode) : ℝ :=
  |μ.avg (fun x => publicDifference (base x) (A x) c D Q d (fit x) m)|

def publicJointFail : ℝ :=
  μ.avg (fun x => publicSelFail (base x) (publicChooser (base x) (A x) c D Q d (fit x)))

variable [Fintype (Setup p u)]

theorem publicCCA_joint (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicJointFail μ base A c D Q d fit ≤ δ) :
    publicJointAdv μ base A c ≤ publicLoss μ p base u c Q d L hL δ
      (publicJointCPA μ base A c D Q d fit) := by
  refine joint_loss μ p base u c Q d L hL
    (fun x => publicSource (base x) (A x) c true - publicSource (base x) (A x) c false)
    (fun x => publicSelFail (base x) (publicChooser (base x) (A x) c D Q d (fit x)))
    (fun x => publicDifference (base x) (A x) c D Q d (fit x)) ?_ hδ
    (fun x => publicCCA_signedSetup (base x) (A x) c D Q d (fit x) large L hL size)
  intro x
  rw [publicChooser_eq]
  exact (const_mean (law p u) 0).ge.trans (mean_mono _ fun θ _ =>
    picked_nonneg (base x) (A x θ.2.1) c Q θ)

end
end Frodo.Security.SeedOnly.Wire
