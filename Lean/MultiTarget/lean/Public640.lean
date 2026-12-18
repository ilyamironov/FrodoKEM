import SelBits
import EqualJoint

/-!
# Public expansion at the smaller FrodoKEM-640 query limits

The transform and decapsulation caps are `3 * 2^32` and `2^32`, respectively.
Both CPA modes use the challenger's table and the same public selector.
For a sampled setup the selection premise is on the mean, not on each setup.
-/
namespace Frodo.Security.MultiTarget640
open Frodo SeedOnly.Wire Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Figure5Expansion
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] [Fintype (Setup p u)]
    (level : p.level = .l640) (variant : p.variant = .standard)

section Fixed
variable (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c] (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32)
local notation "tests" => pkeAdv base c (publicTest base A c D Q d fit)
include level variant hu hc hQ hd

/-- The Table 4 single-user bound suffices, with no restriction on direct reads of T. -/
theorem publicTable4 :
    publicAdv base A c ≤
      min (2^35 * tests .once + (2:ℝ)^(-(35.53:ℝ)))
          (4 * tests (.amplified 185364 (by decide)) + (2:ℝ)^(-(35.53:ℝ))) := by
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  have rate := (publicSelFail_le_worst base (publicChooser base A c D Q d fit)).trans
    (publicWorst_le_union p u)
  exact Bits640.byTable4 p level variant base u c Q d 185364 (by decide) hu hc hQ hd rfl tests
    (publicCCA_of_le base A c D Q d fit (EqualLimits.seed_large p variant) 185364
      (by decide) size _ rate)

/-- The selector sees both tags of T. Its failure rate suffices for both modes. -/
theorem publicSelected
    (rate : publicSelFail base (publicChooser base A c D Q d fit) ≤ (2:ℝ)^(-(134:ℝ))) :
    publicAdv base A c ≤
      min (2^35 * tests .once + (2:ℝ)^(-(54.99:ℝ)))
          (4 * tests (.amplified 185364 (by decide)) + (2:ℝ)^(-(52.58:ℝ))) := by
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  exact Bits640.selected134 p level variant base u c Q d 185364 (by decide) hu hc hQ hd rfl
    tests rate (publicCCA_of_le base A c D Q d fit (EqualLimits.seed_large p variant) 185364
      (by decide) size _ le_rfl)
end Fixed

section Joint
open private EqualLimits.mean_loss from EqualJoint
variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
    (A : X → Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32)
local notation "tests" => publicJointCPA μ base A c D Q d fit

include level variant hu hc hQ hd in
/-- Average the signed differences before taking absolute values. Only the
    duplicate-key term varies with `x` in the final numerical comparison. -/
theorem publicJointSelected (rate : publicJointFail μ base A c D Q d fit ≤ (2:ℝ)^(-(134:ℝ))) :
    publicJointAdv μ base A c ≤
      min (2^35 * tests .once + (2:ℝ)^(-(54.99:ℝ)))
          (4 * tests (.amplified 185364 (by decide)) + (2:ℝ)^(-(52.58:ℝ))) := by
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  apply (publicCCA_joint μ base A c D Q d fit (EqualLimits.seed_large p variant) 185364
    (by decide) size _ le_rfl).trans
  rw [EqualLimits.mean_loss]
  refine le_trans ?_ (μ.avg_const _).le
  apply μ.avg_mono
  intro x
  exact Bits640.selected134 p level variant (base x) u c Q d 185364 (by decide)
    hu hc hQ hd rfl tests rate le_rfl
end Joint

end
end Frodo.Security.MultiTarget640
