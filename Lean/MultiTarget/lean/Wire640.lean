import EndToEnd
import Signed640

/-! Numeric consequences for standard FrodoKEM-640 with a strategy
    independent of the expansion table T. For direct access to T, see
    `Public640`. The same hidden bit is used for all users and slots.
    The two PKE modes refer to the same ciphertext budget, with a different
    number of invocations of the underlying simulation. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] [Fintype (Setup p u)]
    (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32)

private theorem seed_640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard) :
    4 ≤ Fintype.card (Seed p) := by
  simp [Figure5Profile.Seed,Figure5ExpansionAtom.byte_card,Profile.seedSEBytes,Profile.secBytes,
    Profile.b,level,variant]

include level variant hu hc hQ hd

/-- The union-bound version uses the checked single-user error bound.
    There is no extra hardness or correctness hypothesis. -/
theorem table4_640 :
    let P := pkeAdv base c (tester base A c D Q d fit)
    Parallel.ScoreCarry.measuredAdv base A c ≤
      min (2^35 * P .once + (2:ℝ)^(-(35.53:ℝ)))
          (4 * P (.amplified 185364 (by decide)) + (2:ℝ)^(-(35.53:ℝ))) := by
  intro P
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  exact Bits640.byTable4 p level variant base u c Q d 185364 (by decide)
    hu hc hQ hd rfl P
    (union_bound base A c D Q d fit (seed_640 p level variant) 185364 (by decide) size)

/-- The sharper estimate depends on the stated worst-user statistic.
    All decimal exponents are interpreted as exact real powers of two. -/
theorem statistical_640 (avg : risk p base u c ≤ (2:ℝ)^(-(118.032:ℝ))) :
    let P := pkeAdv base c (tester base A c D Q d fit)
    Parallel.ScoreCarry.measuredAdv base A c ≤
      min (2^35 * P .once + (2:ℝ)^(-(46.85:ℝ)))
          (4 * P (.amplified 185364 (by decide)) + (2:ℝ)^(-(46.83:ℝ))) := by
  intro P
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  exact Bits640.statistical p level variant base u c Q d 185364 (by decide)
    hu hc hQ hd rfl P le_rfl
    (end_to_end base A c D Q d fit (seed_640 p level variant) 185364 (by decide) size _ avg)

end
end Frodo.Security.SeedOnly.Wire
