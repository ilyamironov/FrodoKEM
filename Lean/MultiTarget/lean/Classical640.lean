import ClassicalDLWE

/-! The public-choice entry for the classical multi-user 640 game. No
statistical or independent-noise numerical input is left as a hypothesis:
`frequency640` and the linear transfer estimate cover both. -/
namespace Frodo.Security.Figure5Matching
open Frodo Figure5Profile Figure5Expansion
open Figure5CrossReject (decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open private rows from SecurityProofs.Figure5.MatchingCCA
open private covered_union from SecurityProofs.Figure5.WeightIdeal
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
  (u cap q b : ℕ) [NeZero u] (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
  (bg : Primitives) (A : MatrixOracle p × Setup p → Attacker p u)
  (budget : ∀ w, Counted p u q b (fun x => A (w,x)))
  (hf : ∀ x pp, Within publicF (A x pp) q) (hd : ∀ x pp, Within decapsCost (A x pp) q)
  (ok : gaussGame p u cap (generatorPrimitives p bg) A none = 0) (hb : b ≤ 2^96+3*2^64)

local notation "oracle" => generatorPrimitives p bg
local notation "coverRows" => gaussRows p u cap oracle A

/-- One n-sample normal-form test, not the old `selectorGap640` with its seed input. -/
def classicalGap640 : ℝ :=
  classicalGap bg A budget (fit640 p level variant u hu).some coverRows
    (frequency640 p level variant u hu) cap

local notation "gap" => classicalGap640 p level variant u cap q b hu bg A budget

include hc hq hf hd hb in
/-- One explicit joint CPA test, retaining the full dependence on the gap.
`GaussianConclusion` just packages the Table 3 games and CPA legality. -/
theorem classicalCCA640_nfDLWE :
    GaussianConclusion p u cap oracle A ok (columnLossTight gap) := by
  let family := fun w => matrixFamily p (oracle w)
  have cover : ∀ x : MatrixOracle p × Setup p,
      rows (pke p (model p (family x.1) x.2)) (wire p) u cap (A x) ⊆ coverRows :=
    fun x => Finset.Subset.trans (unionRows_cover p u cap (family x.1) (fun t => A (x.1,t)) x.2)
      (covered_union (fun w => unionRows p u cap (family w) (fun t => A (w,t))) x.1)
  obtain ⟨legal,h⟩ := cca_joint640_weighted_tight p level variant u cap q hu hc hq family A
    coverRows cover (fun x => (budget x.1).within x.2) hf hd ok
  have rate := weighted_nfDLWE bg A budget (fit640 p level variant u hu).some coverRows
    (frequency640 p level variant u hu) cap (by rw [hq]; positivity)
  have price := column_charge640 p level variant u cap q b hu hc hq hb gap (abs_nonneg _)
  refine ⟨legal, ?_⟩
  rw [add_assoc] at h
  exact h.trans_le (add_le_add le_rfl (add_le_add le_rfl (rate.trans price)))

include hc hq hf hd hb in
/-- Page 7, u=2^32, c=2^64: the paper's uniform-A hypothesis suffices. -/
theorem classicalCCA640_bits (hard : gap ≤ 1/2^33) :
    GaussianConclusion p u cap oracle A ok (1/(2:ℝ)^(62.19:ℝ)) := by
  obtain ⟨legal,h⟩ := classicalCCA640_nfDLWE p level variant u cap q b hu hc hq bg A budget hf hd ok hb
  exact ⟨legal, h.trans_le (add_le_add le_rfl (columnLossTight_le
    (hard.trans (by norm_num : (1:ℝ)/2^33 ≤ 1/2^32))))⟩

end
end Frodo.Security.Figure5Matching
