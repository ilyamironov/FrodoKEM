import Selector.GaussianProfile
import Selector.GaussianBudget
import Selector.CertPrice
import Selector.ColumnGenerator

/-! # The induced test and the weighted correctness term
The decision gap averages over the entire matrix setup. There is no
per-table hardness hypothesis. The two expansion tables are shared. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {W : Type} [Fintype W] [Nonempty W]

def gaussRule (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (base : W → Primitives)
    (A : W × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x))) (tape : Finset Bits)
    (w : W) : SeedMap → PublicRule p u :=
  makeRule p u cap q b (matrixFamily p (base w)) (fun x => A (w,x)) tape (budget w)
    (fit640 p level variant u hu).some

def gaussDesign (p : Profile) (base : W → Primitives) (w : W) (h : SeedMap) :=
  design p (matrixFamily p (base w) h)

def gaussGen (p : Profile) (base : W → Primitives) (w : W) :=
  (Frodo.AlgebraicIetf.ops p (base w)).gen

theorem weighted_gaussian640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (budget : ∀ w, Counted p u q b (fun x => A (w,x))) (hb : b ≤ 2^96+3*2^64)
    (tape : Finset Bits) {d c : ℕ} {B l e : ℝ} (hp : Gaussian.profile d c B l) (he : 0 ≤ e)
    (gaps : Gaussian.JointGaps (gaussRule p level variant u cap q b hu base A budget tape)
      (gaussDesign p base) (gaussGen p base) (wordLaw p) d c e) :
    mean (fun w => Figure5MixtureSecurity.mean (setupLaw p) (fun x =>
      weighted (pke p (model p (matrixFamily p (base w)) x)) (wire p) u cap (A (w,x)) tape)) ≤
      Gaussian.factor B l e / 2^(74.352:ℝ) := by
  have hn : p.n = 640 := by simp [Profile.n, level]
  obtain ⟨F,matching,freq⟩ := gauss_certificate p level variant u hu
  have hR := Gaussian.factor_ge_one B l e hp.range.1 hp.range.2.1 hp.range.2.2.1 he
  have price := Gaussian.charge640 hR freq (transfer640_le p level variant u cap q b hu hc hq hb)
  let v := fun w => mean (fun h => freshScore (displayed p (matrixFamily p (base w) h))
    (bufferRate p) (weights p u cap q (matrixFamily p (base w)) (fun x => A (w,x)) tape h))
  have ans : mean v ≤ Gaussian.factor B l e * (F.estimate p.n).delta :=
    Gaussian.joint_selection (Z:=Bytes 16) (S:=Bytes 16) (V:=Buffers p) (n:=p.n) (D:=p.d)
      (gaussRule p level variant u cap q b hu base A budget tape)
      (gaussDesign p base) (gaussGen p base) (wordLaw p)
      (fun w => matrixFamily_design p (base w)) hu hn F Cert640.distFreq matching
      (readKey p) (bufferRate p) (read_law p) (rate_bound p) hp he gaps
  have scale (r : ℝ) (f : W → ℝ) :
      mean (fun w => r * f w) = r * mean f := by
    simp only [mean, ← Finset.mul_sum, mul_div_assoc]
  refine le_trans (b := mean (fun w => (q:ℝ) * (v w + transferCost p u cap q b))) ?_ ?_
  · exact mean_le _ _ fun w => weighted_of_fresh (cap:=cap) (family:=matrixFamily p (base w))
      (tape:=tape) (by rw [hq]; positivity) (budget w) (fit640 p level variant u hu).some (v w) le_rfl
  · rw [scale, mean_add_const, show (q:ℝ) = 2^64 by rw [hq]; norm_num]
    exact (mul_le_mul_of_nonneg_left (add_le_add ans le_rfl) (by positivity)).trans price

end
end Frodo.Security.Figure5Matching
