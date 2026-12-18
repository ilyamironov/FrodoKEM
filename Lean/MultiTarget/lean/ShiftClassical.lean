import ShiftColumn
import ShiftCertificate
import ClassicalComparison

/-! One-shift column reduction for the actual Figure 5 classical selector.
The adversary's program supplies the classical access bound; the construction
never presupposes a bound on its shifted selection probability. -/
namespace Frodo.Security.Figure5Matching
open Frodo Algebraic Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open GHS25.Selector
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (columnGap)
open private matrix_mean classical_fresh from ClassicalDLWE
open private Comparison.selected_cell from ClassicalComparison
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {p : Profile} {u q b : ℕ} [NeZero u]
  (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p u)
  (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
  (fit : Fin u ↪ Seed p) (tape : Finset Bits)

local notation "bg₀" => generatorPrimitives p bg
local notation "fam₀" => (fun w => matrixFamily p (bg₀ w))
local notation "seedLaw" => Law.uniform SeedMap

def classicalOneShiftGap (cap : ℕ) (ν : Law (Residue p.d)) : ℝ :=
  columnGap (wordLaw p) (OneShift.test seedLaw id
    (classicalRule bg A budget fit tape cap) (wordLaw p) ν)

/-- Average over public matrices and the seed map before taking the gap.
The linear transfer cost is additive, outside the fractional power. -/
theorem weighted_oneShift (cap : ℕ) (hq : 0 < q) (F : OneShift.Parameters (Residue p.d)) :
    Figure5MixtureSecurity.mean (jointSetup (MatrixOracle p) p) (fun x =>
      weighted (pke p (model p (fam₀ x.1) x.2)) (wire p) u cap (A x) tape) ≤
      (q:ℝ) * (F.price (wordLaw p) u (OneShift.entry p)
        (classicalOneShiftGap bg A budget fit tape cap F.ν) + transferCost p u cap q b) := by
  let v := fun w => mean (fun h => freshScore (displayed p (fam₀ w h)) (bufferRate p)
    (weights p u cap q (fam₀ w) (fun x => A (w,x)) tape h))
  have ans : mean v ≤ F.price (wordLaw p) u (OneShift.entry p)
      (classicalOneShiftGap bg A budget fit tape cap F.ν) := by
    have sel := OneShift.selected_rate seedLaw id (classicalRule bg A budget fit tape cap)
      (wordLaw p) p.b (wordLaw_symm p) F
    rw [matrix_mean] at sel
    refine le_trans (le_of_eq ?_) sel
    exact equal_means _ _ fun w => equal_means _ _ fun h => classical_fresh bg A budget fit tape cap w h
  rw [jointSetup_mean]
  refine le_trans (b := mean (fun w => (q:ℝ) * (v w + transferCost p u cap q b))) ?_ ?_
  · exact mean_le _ _ fun w => weighted_of_fresh (family:=fam₀ w) (cap:=cap)
      (tape:=tape) hq (budget w) fit (v w) le_rfl
  · have scale (r : ℝ) (f : MatrixOracle p → ℝ) :
        mean (fun w => r * f w) = r * mean f := by
      simp only [mean, ← Finset.mul_sum, mul_div_assoc]
    rw [scale, mean_add_const]
    exact mul_le_mul_of_nonneg_left (add_le_add ans le_rfl) (Nat.cast_nonneg q)

/-- The compact classical CCA comparison names the same profile test as the
original game. A uniform single-column gap is charged only on independent noise. -/
theorem classicalCCA_oneShift (std : p.variant = .standard) (cap qF qD : ℕ) (hq : 0 < q)
    (hf : ∀ x pp, Within publicF (A x pp) qF) (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (ok : gaussGame p u cap bg₀ A none = 0) (F : OneShift.Parameters (Residue p.d)) :
    let B := fun t : MatrixOracle p × Setup p =>
      profileTest p u cap (fam₀ t.1) (fun s => A (t.1,s)) (gaussRows p u cap bg₀ A) t.2
    let E := fun t : MatrixOracle p × Setup p => pke p (model p (fam₀ t.1) t.2)
    let gap := classicalOneShiftGap bg A budget fit (gaussRows p u cap bg₀ A) cap F.ν
    let rate := F.price (wordLaw p) u (OneShift.entry p) gap + transferCost p u cap q b
    ∃ legal : sharedCPA (jointSetup (MatrixOracle p) p) E u cap B none = 0,
      let M := (2:ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      Figure5MixtureSecurity.advantage (gaussGame p u cap bg₀ A) ok ≤
        Figure5MixtureSecurity.advantage (sharedCPA (jointSetup (MatrixOracle p) p) E u cap B) legal +
        (q:ℝ)*rate + (((q:ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro B E gap rate
  apply cca_joint_compact p std u cap q qF qD bg₀ A (fun x => (budget x.1).within x.2) hf hd ok rate
  · have hg : 0 ≤ gap := abs_nonneg _
    have hu : 1 ≤ (u:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    have hδ : 0 ≤ table4 p := by unfold table4; positivity
    have hc : 0 ≤ transferCost p u cap q b := by
      have hs := sub_nonneg.mpr hu
      unfold transferCost GHS25.Selector.ClassicalAccess.correction
      positivity
    refine add_nonneg (add_nonneg ?_ (mul_nonneg (F.coeff_nn _ (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (by positivity) _))) hc
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((Law.iid (wordLaw p) (Fin (p.n+p.n))).nonneg i) (le_max_right _ _))
  · exact weighted_oneShift bg A budget fit (gaussRows p u cap bg₀ A) cap hq F

end
end Frodo.Security.Figure5Matching
