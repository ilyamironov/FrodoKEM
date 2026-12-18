import ClassicalRows

/-! Specializations of the classical game, not just of its scalar loss.
The three rows follow the message lengths of the supplied standard profile.
Both single-user columns coincide; only the public-choice column uses DLWE. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

namespace Comparison

def single (p : Profile) : ℝ := match p.level with
  | .l640 => 62.41 | .l976 => 126.41 | .l1344 => 188.16

def worst (p : Profile) : ℝ × ℝ := match p.level with
  | .l640 => (118.032, 54.02) | .l976 => (175.928, 111.92) | .l1344 => (227.399, 163.39)

def selected (p : Profile) : ℝ × ℝ := match p.level with
  | .l640 => (137.35, 62.19) | .l976 => (198.27, 126.18) | .l1344 => (250.14, 186.05)

private theorem single_cell (p : Profile) :
    ClassicalTable.Single (8*p.secBytes) ((FailureBounds.failureTenths (SamplerLaw.level p):ℝ)/10)
      (single p) := by
  cases lev : p.level <;>
    norm_num [Profile.secBytes, Profile.b, lev, SamplerLaw.level, FailureBounds.failureTenths, single]
  · convert ClassicalTable.single640 using 1 <;> norm_num
  · convert ClassicalTable.single976 using 1 <;> norm_num
  · convert ClassicalTable.single1344 using 1 <;> norm_num

private theorem worst_cell (p : Profile) :
    ClassicalTable.Cell (8*p.secBytes) (2^32) (2^64) (worst p).1 (worst p).2 := by
  cases lev : p.level <;> simp only [worst, Profile.secBytes, Profile.b, lev]
  · exact ClassicalTable.statistical640
  · exact ClassicalTable.statistical976
  · exact ClassicalTable.statistical1344

private theorem selected_cell (p : Profile) :
    ClassicalTable.Cell (8*p.secBytes) (2^32) (2^64) (selected p).1 (selected p).2 := by
  cases lev : p.level <;> simp only [selected, Profile.secBytes, Profile.b, lev]
  · exact ClassicalTable.publicChoice640
  · exact ClassicalTable.publicChoice976
  · exact ClassicalTable.publicChoice1344

variable {p : Profile} (std : p.variant = .standard) {b : ℕ}
  {W : Type} [Fintype W] [Nonempty W] (base : W → Primitives)

include std in
theorem single_bits (cap : ℕ) (caps : cap = 1 ∨ cap = 2^64)
    (A : W × Setup p → Attacker p 1)
    (budget : ∀ w, Counted p 1 (2^64) b (fun z => A (w,z)))
    (hf : ∀ z pp, Within publicF (A z pp) (2^64)) (hd : ∀ z pp, Within decapsCost (A z pp) (2^64))
    (ok : gaussGame p 1 cap base A none = 0) : classicalResult p 1 cap base A ok (single p) := by
  have rate : classicalWorst p 1 ≤ (2:ℝ)^(-((FailureBounds.failureTenths (SamplerLaw.level p):ℝ)/10)) := by
    simpa only [table4, neg_div] using classicalWorst_one p
  refine classicalCCA_statistical std cap base A budget hf hd ok ?_ rate
  rcases caps with h|h
  · rw [h]; exact (single_cell p).1
  · rw [h]; exact (single_cell p).2

include std in
theorem statistical_bits (A : W × Setup p → Attacker p (2^32))
    (budget : ∀ w, Counted p (2^32) (2^64) b (fun z => A (w,z)))
    (hf : ∀ z pp, Within publicF (A z pp) (2^64)) (hd : ∀ z pp, Within decapsCost (A z pp) (2^64))
    (ok : gaussGame p (2^32) (2^64) base A none = 0)
    (noise : classicalWorst p (2^32) ≤ (2:ℝ)^(-(worst p).1)) :
    classicalResult p (2^32) (2^64) base A ok (worst p).2 :=
  classicalCCA_statistical std _ base A budget hf hd ok (worst_cell p) noise

include std in
theorem selected_bits (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p (2^32))
    (budget : ∀ w, Counted p (2^32) (2^64) b (fun z => A (w,z)))
    (hf : ∀ z pp, Within publicF (A z pp) (2^64)) (hd : ∀ z pp, Within decapsCost (A z pp) (2^64))
    (ok : gaussGame p (2^32) (2^64) (generatorPrimitives p bg) A none = 0)
    (fit : Fin (2^32) ↪ Seed p) {grid : ℕ} (F : FrequencyData p (2^32) grid)
    (price : 2*(F.estimate p.n).delta + transferCost p (2^32) (2^64) (2^64) b ≤ (2:ℝ)^(-(selected p).1))
    (hard : classicalGap bg A budget fit (gaussRows p (2^32) (2^64) (generatorPrimitives p bg) A) F
      (2^64) ≤ 1/2^33) :
    classicalResult p (2^32) (2^64) (generatorPrimitives p bg) A ok (selected p).2 :=
  classicalCCA_nfDLWE std rfl bg A budget hf hd ok fit F (selected_cell p) price hard

end Comparison
end
end Frodo.Security.Figure5Matching
