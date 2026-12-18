import StandardDLWE
import Selector.GaussianCCA
import Selector.GaussianGenerator
import Selector.DuplicateColumn

/-! # Classical selection for the public matrix oracle

The extra uniform environment of `jointSetup` is the entire matrix table.
The names `gaussRows`, `gaussGame` and `GaussianConclusion` refer to generic
Figure 5 definitions: neither the sampler nor the column test here uses a
Gaussian. The gap is for a single (A,y) input with Table 3 coefficients.
-/
namespace Frodo.Security.Figure5Matching
open Frodo Algebraic Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo
open private buffer_law seed_law from Selector.FigureFresh
open private mean_uniform from Selector.FigureJoint
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

abbrev MatrixOracle (p : Profile) := Bytes 16 → Mat p.d p.n p.n

variable {p : Profile} {u cap q b grid : ℕ} [NeZero u]
  (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p u)
  (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
  (fit : Fin u ↪ Seed p) (tape : Finset Bits) (F : FrequencyData p u grid)

local notation "base" => generatorPrimitives p bg
local notation "family" => (fun w => matrixFamily p (base w))
local notation "seedLaw" => Law.uniform SeedMap

/-- Reorder the two independent public draws. Neither the master-seed map
nor the planted address is given to the column distinguisher as advice. -/
private theorem matrix_mean {M : Type} [Fintype M] [Nonempty M]
    (f : SeedMap × (Bytes 16 → M) → ℝ) :
    (matrixSetup seedLaw (Bytes 16) M).avg f = mean (fun w => mean (fun h => f (h,w))) := by
  have split : (matrixSetup seedLaw (Bytes 16) M).avg f =
      (seedLaw).avg fun h => ((Law.uniform M).iid (Bytes 16)).avg fun w => f (h,w) :=
    GHS25.Selector.Seed.joint_avg _ _ _
  rw [split, ← mean_uniform, mean_comm (X:=Bytes 16 → M)]
  exact equal_means _ _ (fun h => seed_law _)

/-- Selection from the actual normalized visits, in the order of `matrixSetup`. -/
def classicalRule (cap : ℕ) (x : SeedMap × MatrixOracle p) : PublicRule p u :=
  makeRule p u cap q b (family x.2) (fun s => A (x.2,s)) tape (budget x.2) fit x.1

/-- The signed difference is averaged over both public draws *before* taking
its absolute value. In particular this is not a seeded-column gap. -/
def classicalGap (cap : ℕ) : ℝ :=
  columnGap (wordLaw p) (nfDistinguisher seedLaw id
    (classicalRule bg A budget fit tape cap) F)

omit [NeZero u] in
private theorem classical_fresh (cap : ℕ) (w : MatrixOracle p) (h : SeedMap) :
    freshScore (displayed p (family w h)) (bufferRate p)
      (weights p u cap q (family w) (fun s => A (w,s)) tape h) =
    ((classicalRule bg A budget fit tape cap (h,w)).experiment
      (fun z => w (h z)) (wordLaw p)).risk (GHS25.Selector.Shift.Frodo.p (wordLaw p) p.b) := by
  have gen : design p (family w h) = fun z => w (h z) := by
    funext z
    exact (matrixFamily_design p (base w) h z).trans (generatorPrimitives_gen p bg w (h z))
  rw [← gen]
  let E := (classicalRule bg A budget fit tape cap (h,w)).experiment (design p (family w h)) (wordLaw p)
  unfold freshScore
  rw [GHS25.Selector.Shift.Experiment.risk, seed_law]
  apply equal_means
  intro z
  refine Eq.trans ?_ (buffer_law (I:=Fin u) ((wordLaw p).iid (Fin (p.n+p.n))) (readKey p)
    (read_law p) (fun t => ∑ i, E.choose z (E.columns z t) i *
      GHS25.Selector.Shift.Frodo.p (wordLaw p) p.b t i))
  simp only [rate_eq_key]
  rfl

/-- Equation (4) for the classical selector used in (2). `weighted_of_fresh`
discharges the shared-oracle step via `weights_transfer` and the counted
source program. The correction is paid once and outside the DLWE factor. -/
theorem weighted_nfDLWE (cap : ℕ) (hq : 0 < q) :
    Figure5MixtureSecurity.mean (jointSetup (MatrixOracle p) p) (fun x =>
      weighted (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) tape) ≤
      (q:ℝ) * selectionBound p u cap q b (classicalGap bg A budget fit tape F cap)
        (F.estimate p.n).delta := by
  let v := fun w => mean (fun h => freshScore (displayed p (family w h)) (bufferRate p)
    (weights p u cap q (family w) (fun x => A (w,x)) tape h))
  have ans : mean v ≤ (1 + 2*(u:ℝ)*classicalGap bg A budget fit tape F cap)*(F.estimate p.n).delta := by
    have sel := selected_rate_nfDLWE seedLaw id (classicalRule bg A budget fit tape cap) F
    rw [matrix_mean] at sel
    rw [show (u:ℝ) = Fintype.card (Fin u) by simp]
    refine le_trans (le_of_eq ?_) sel
    exact equal_means _ _ fun w => equal_means _ _ fun h => classical_fresh bg A budget fit tape cap w h
  rw [jointSetup_mean]
  refine le_trans (b := mean (fun w => (q:ℝ) * (v w + transferCost p u cap q b))) ?_ ?_
  · exact mean_le _ _ fun w => weighted_of_fresh («family»:=family w) (cap:=cap)
      (tape:=tape) hq (budget w) fit (v w) le_rfl
  · have scale (r : ℝ) (f : MatrixOracle p → ℝ) :
        mean (fun w => r * f w) = r * mean f := by
      simp only [mean, ← Finset.mul_sum, mul_div_assoc]
    rw [scale, mean_add_const]
    exact mul_le_mul_of_nonneg_left (add_le_add ans le_rfl) (Nat.cast_nonneg q)

end
end Frodo.Security.Figure5Matching
