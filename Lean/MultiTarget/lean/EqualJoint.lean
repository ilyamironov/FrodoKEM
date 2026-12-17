import EqualRows
import PublicJoint

/-!
# Numerical quantum reductions for sampled matrix setups

Average the duplicate-key probability over the same setup as the games.
The CPA terms here are absolute values of signed differences averaged
over the whole setup. Both modes use the same PK-FAIL game.
-/
namespace Frodo.Security.SeedOnly.Wire.EqualLimits
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Rewind
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5500
set_option exponentiation.threshold 1024
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {X : Type} [Fintype X] (μ : Law X)
    {p : Profile} (base : X → Ietf.Primitives)

/-- Only the duplicate-key probability varies inside this average.
In particular, P is the same pair of CPA advantages throughout. -/
private theorem mean_loss (p : Profile) (u c Q d L : ℕ) (hL : 1 ≤ L)
    (δ : ℝ) (P : Public.Mode → ℝ) :
    publicLoss μ p base u c Q d L hL δ P =
      μ.avg (fun x => Bits640.full p (base x) u c Q d L hL δ P) := by
  unfold publicLoss Bits640.full
  dsimp only
  rw [publicAvgAdd,publicAvgAdd,publicAvgAdd,publicAvgAdd,
    Law.avg_const,Law.avg_const,Law.avg_const,Law.avg_const]
  rfl

/-- The common limits make the 640 bound vacuous even when the
adversary can correlate its strategy with the sampled setup. -/
theorem joint640 (lev : p.level = .l640) (u c : ℕ) (δ : ℝ)
    (P : Public.Mode → ℝ) (nn : ∀ m, 0 ≤ P m) :
    512 ≤ publicLoss μ p base u c (3*2^64) (2^64) 12148002000 (by decide) δ P := by
  have hm : Fintype.card (Field p) = 2^128 := by
    simp [Figure5Profile.Field, Figure5ExpansionAtom.byte_card, Profile.secBytes, Profile.b, lev]
  rw [mean_loss]
  apply (μ.avg_const 512).ge.trans
  apply μ.avg_mono
  intro x
  refine le_trans ?_ (full_floor p (base x) u c (3*2^64) (2^64)
    12148002000 (by decide) amplification_minimum.1 δ P nn)
  norm_num [hm]

variable {u n : ℕ} {W : Type} [Fintype W] [NeZero u] [LinearOrder (Derive p)]
    [Fintype (Setup p u)] (A : X → Table p → Parallel.Strategy p W n u)
    (c D : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D (3*2^64) (2^64))

local notation "cpa" => publicJointCPA μ base A c D (3*2^64) (2^64) fit
local notation "selected" => publicJointFail μ base A c D (3*2^64) (2^64) fit

private theorem both (large : 4 ≤ Fintype.card (Seed p)) (δ r s : ℝ)
    (rate : selected ≤ δ)
    (bound : ∀ x, Bits640.full p (base x) u c (3*2^64) (2^64) 12148002000
      (by decide) δ cpa ≤ row cpa r s) :
    publicJointAdv μ base A c ≤ row cpa r s := by
  apply (publicCCA_joint μ base A c D (3*2^64) (2^64) fit large 12148002000
    (by decide) amplification_minimum.1 δ rate).trans
  rw [mean_loss]
  exact (μ.avg_mono bound).trans_eq (μ.avg_const _)

omit [NeZero c] in
theorem selected_le_worst : selected ≤ publicWorst p u := by
  unfold publicJointFail
  exact (μ.avg_mono fun x => publicSelFail_le_worst (base x)
    (publicChooser (base x) (A x) c D (3*2^64) (2^64) (fit x))).trans_eq (μ.avg_const _)

variable (std : p.variant = .standard) (hu : u ≤ 2^32) (hc : c ≤ 2^64)

omit [NeZero c] in
private theorem single_rate (one : u = 1) : selected ≤ table4 p := by
  apply (selected_le_worst μ base A c D fit).trans
  apply (publicWorst_le_union p u).trans
  simp [one]

include std hc in
theorem jointSingle976 (lev : p.level = .l976) (one : u = 1) :
    publicJointAdv μ base A c ≤ row cpa 54.99 52.58 := by
  exact both μ base A c D fit (seed_large p std) _ _ _ (single_rate μ base A c D fit one)
    (fun x => single976 p std (base x) u c (by omega) hc _ _ lev (table4_976 lev))

include std hc in
theorem jointSingle1344 (lev : p.level = .l1344) (one : u = 1) :
    publicJointAdv μ base A c ≤ row cpa 116.93 115.90 := by
  exact both μ base A c D fit (seed_large p std) _ _ _ (single_rate μ base A c D fit one)
    (fun x => single1344 p std (base x) u c (by omega) hc _ _ lev (table4_1344 lev))

include std hu hc in
/-- For 976, take either the worst-user or the computational estimate.
The premises refer to the two failure rates, before the CCA reduction. -/
theorem joint976 (lev : p.level = .l976) :
    (publicWorst p u ≤ (2:ℝ)^(-(175.928:ℝ)) →
      publicJointAdv μ base A c ≤ row cpa 40.75 40.75) ∧
    (selected ≤ (2:ℝ)^(-(198.27:ℝ)) →
      publicJointAdv μ base A c ≤ row cpa 54.99 52.58) := by
  have large := seed_large p std
  constructor
  · intro stat
    exact both μ base A c D fit large _ _ _ (selected_le_worst μ base A c D fit)
      (fun x => statistical976 p std (base x) u c hu hc _ _ lev stat)
  · intro rate
    exact both μ base A c D fit large _ _ _ le_rfl
      (fun x => dlwe976 p std (base x) u c hu hc _ _ lev rate)

include std hu hc in
/-- The same two alternatives for 1344. Neither premise asserts a
numerical advantage for a DLWE distinguisher. -/
theorem joint1344 (lev : p.level = .l1344) :
    (publicWorst p u ≤ (2:ℝ)^(-(227.399:ℝ)) →
      publicJointAdv μ base A c ≤ row cpa 92.22 92.22) ∧
    (selected ≤ (2:ℝ)^(-(250.14:ℝ)) →
      publicJointAdv μ base A c ≤ row cpa 114.88 114.56) := by
  have large := seed_large p std
  constructor
  · intro stat
    exact both μ base A c D fit large _ _ _ (selected_le_worst μ base A c D fit)
      (fun x => statistical1344 p std (base x) u c hu hc _ _ lev stat)
  · intro rate
    exact both μ base A c D fit large _ _ _ le_rfl
      (fun x => dlwe1344 p std (base x) u c hu hc _ _ lev rate)

end
end Frodo.Security.SeedOnly.Wire.EqualLimits
