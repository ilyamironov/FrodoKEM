import OnePassGames
import OnePassProfile

/-!
# The one-pass bound in equation (6)

The matrix setup is the last random variable to average. Only now do
we take the absolute value of the signed CPA difference. The resulting
bound has CPA factor 5t/3, which we relax to 2t in the published form.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open GHS25.Selector.Shift (Law)
open private avgFailure from PublicJoint
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {X : Type} [Fintype X] (μ : Law X)

private theorem average_once (p : Profile) (base : X → Ietf.Primitives) (u c Q d : ℕ)
    (s r Δ : X → ℝ) (nn : ∀ x, 0 ≤ r x)
    (step : ∀ x, |s x| ≤ onePassError p (base x) u c Q d (r x) +
      ((5/3)*((Q+d:ℕ):ℝ)*Δ x +
        (80/3)*((Q+d:ℕ):ℝ)^2*Public.tau (GHS5.Slot u c) (Salt p)/Fintype.card (Field p))) :
    |μ.avg s| ≤ onePassLoss μ p base u c Q d (μ.avg r) ((5/3)*((Q+d:ℕ):ℝ)*|μ.avg Δ|) := by
  apply (publicAvgMode μ s (fun x => onePassError p (base x) u c Q d (r x)) Δ
    (a:=(5/3)*((Q+d:ℕ):ℝ)) (by positivity) step).trans
  unfold onePassLoss
  refine add_le_add ?_ le_rfl
  unfold onePassError
  dsimp only
  rw [publicAvgAdd, publicAvgAdd, publicAvgAdd, Law.avg_const, Law.avg_const,
    ← Law.mul_avg, publicAvgAdd, publicAvgAdd, Law.avg_const, Law.avg_const]
  have h := avgFailure μ Q d (spreadCap p) (GHS5.tau u c (Salt p)) r nn le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h le_rfl) le_rfl) (by norm_num))

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : X → Ietf.Primitives)
    (A : X → Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    [Fintype (Setup p u)]

local notation "cpa" => publicJointCPA μ base A c D Q d fit Public.Mode.once
local notation "selected" => publicJointFail μ base A c D Q d fit

omit [NeZero c] [Fintype (Setup p u)] in
/-- The common selector reports a user and the zero message. Its success
is the fresh-encryption failure probability in the paper's game. -/
theorem publicJointFail_eq_message :
    selected = μ.avg (fun x => publicSelFailMessage (base x)
      (publicChooser (base x) (A x) c D Q d (fit x)).withZero) := by
  simp only [publicSelFail_withZero, publicJointFail]

omit [Fintype X] in
private theorem chooser_nonneg (x : X) :
    0 ≤ publicSelFail (base x) (publicChooser (base x) (A x) c D Q d (fit x)) := by
  rw [publicChooser_eq]
  exact (const_mean (law p u) 0).ge.trans (mean_mono _ fun θ _ =>
    picked_nonneg (base x) (A x θ.2.1) c Q θ)

/-- Expanded game bound using one monitor application and one signed
CPA difference averaged over the joint setup law. -/
theorem publicCCA_onePass_expanded (large : 4 ≤ Fintype.card (Seed p)) :
    publicJointAdv μ base A c ≤
      onePassLoss μ p base u c Q d selected ((5/3)*((Q+d:ℕ):ℝ)*cpa) :=
  average_once μ p base u c Q d
    (fun x => publicSource (base x) (A x) c true - publicSource (base x) (A x) c false)
    (fun x => publicSelFail (base x) (publicChooser (base x) (A x) c D Q d (fit x)))
    (fun x => publicDifference (base x) (A x) c D Q d (fit x) .once)
    (chooser_nonneg base A c D Q d fit)
    (fun x => onePass_signedSetup (base x) (A x) c D Q d (fit x) large)

/-- For every budget, including zero, apply the scalar theorem to the
actual CCA game, the one public CPA test and the common selector. -/
theorem publicCCA_onePass_sharp (std : p.variant = .standard) :
    let N := ((u*c:ℕ):ℝ)
    let M := (2:ℝ)^(8*p.secBytes)
    let τ := 1 + N*(N-1)/(2*M^2)
    let t := Q+d
    publicJointAdv μ base A c ≤
      (5/3)*(t:ℝ)*cpa + 16*(Q:ℝ)^2*selected +
      (ReleaseQuantum.kappa .once t*τ*(t:ℝ)^2 + (u.choose 2 : ℝ))/M +
      (if N ≤ (t:ℝ)^2 then 0 else 8*τ*Real.sqrt N/M) := by
  have nn : 0 ≤ selected :=
    (μ.avg_const 0).ge.trans (μ.avg_mono (chooser_nonneg base A c D Q d fit))
  exact onePassProfile μ p std base u c Q d _ _ _
    (publicJointAdv_le_one μ base A c) nn (by unfold publicJointCPA; positivity)
    (publicCCA_onePass_expanded μ base A c D Q d fit (onePassSeedLarge p std))

/-- Equation (6), one-pass row. The correction vanishes for N ≤ t². -/
theorem publicCCA_onePass (std : p.variant = .standard) :
    let N := ((u*c:ℕ):ℝ)
    let M := (2:ℝ)^(8*p.secBytes)
    let τ := 1 + N*(N-1)/(2*M^2)
    let t := Q+d
    publicJointAdv μ base A c ≤
      2*(t:ℝ)*cpa + 16*(Q:ℝ)^2*selected +
      ((if 2^26 ≤ t then 32 else 100)*τ*(t:ℝ)^2 + (u.choose 2 : ℝ))/M +
      (if N ≤ (t:ℝ)^2 then 0 else 8*τ*Real.sqrt N/M) := by
  intro N M τ t
  apply (publicCCA_onePass_sharp μ base A c D Q d fit std).trans
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ)/3 ≤ 2) (Nat.cast_nonneg _)) (abs_nonneg _)

/-- The large-budget coefficient 32 with no additional loss when the
number of challenge slots is at most the square of the query budget. -/
theorem publicCCA_onePass32 (std : p.variant = .standard)
    (budget : 2^26 ≤ Q+d) (slots : u*c ≤ (Q+d)^2) :
    let N := ((u*c:ℕ):ℝ)
    let M := (2:ℝ)^(8*p.secBytes)
    let τ := 1 + N*(N-1)/(2*M^2)
    let t := ((Q+d:ℕ):ℝ)
    publicJointAdv μ base A c ≤
      2*t*cpa + 16*(Q:ℝ)^2*selected + (32*τ*t^2 + (u.choose 2 : ℝ))/M := by
  have small : ((u*c:ℕ):ℝ) ≤ ((Q+d:ℕ):ℝ)^2 := by exact_mod_cast slots
  simpa only [ite_eq_left budget, ite_eq_left small, add_zero] using
    publicCCA_onePass μ base A c D Q d fit std

end
end Frodo.Security.SeedOnly.Wire
