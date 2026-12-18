import SelectionDLWE
import SelectedEnd
import SelBits
import Wire640

/-! Restricted quantum CCA reduction: the measured strategy has no direct
access to the expansion table. The induced selector sees the encryption
rows but not the key rows. For strategies indexed by the shared table,
use `Public640` rather than the seeded-column bounds below. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open private seed_640 from Wire640
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] [Fintype (Setup p u)]
    (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32)

local notation "chooser" => induced base A c D Q d fit

/-- Arbitrary query caps and challenge counts. The only correctness term
is the win probability in the standalone public selection game. -/
theorem cca_selFail (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    Parallel.ScoreCarry.measuredAdv base A c ≤
      Bits640.full p base u c Q d L hL (selFail base chooser)
        (pkeAdv base c (tester base A c D Q d fit)) :=
  selection_end_to_end base A c D Q d fit large L hL size _ (game_eq base A c D Q d fit).ge

include level variant hu hc hQ hd

/-- Direct form of the result with a selection-resistance premise. -/
theorem selected_640 (h : selFail base chooser ≤ (2:ℝ)^(-(134:ℝ))) :
    let P := pkeAdv base c (tester base A c D Q d fit)
    Parallel.ScoreCarry.measuredAdv base A c ≤
      min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
          (4 * P (.amplified 185364 (by decide)) + (2:ℝ)^(-(52.58:ℝ))) := by
  intro P
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  exact Bits640.selected134 p level variant base u c Q d 185364 (by decide)
    hu hc hQ hd rfl P h
    (cca_selFail base A c D Q d fit (seed_640 p level variant) 185364 (by decide) size)

/-- The single seeded-column gap suffices. No external statistical
bound on the worst user is needed. -/
theorem selected_dlwe_640 (h : columnGap640 chooser base level variant hu ≤ 1/2^29) :
    let P := pkeAdv base c (tester base A c D Q d fit)
    Parallel.ScoreCarry.measuredAdv base A c ≤
      min (2^35 * P .once + (2:ℝ)^(-(54.99:ℝ)))
          (4 * P (.amplified 185364 (by decide)) + (2:ℝ)^(-(52.58:ℝ))) :=
  selected_640 level variant base A c D Q d fit hu hc hQ hd
    (selFail_strong chooser base level variant hu h)

/-- A weaker assumption on the decision gap also gives a useful bound. -/
theorem selected_weak_640 (h : columnGap640 chooser base level variant hu ≤ 1/2^21) :
    let P := pkeAdv base c (tester base A c D Q d fit)
    Parallel.ScoreCarry.measuredAdv base A c ≤
      min (2^35 * P .once + (2:ℝ)^(-(54.08:ℝ)))
          (4 * P (.amplified 185364 (by decide)) + (2:ℝ)^(-(52.36:ℝ))) := by
  intro P
  have size := (Bits640.amplification_size Q d 185364 hQ hd rfl).1
  exact Bits640.selected126 p level variant base u c Q d 185364 (by decide)
    hu hc hQ hd rfl P (selFail_weak chooser base level variant hu h)
    (cca_selFail base A c D Q d fit (seed_640 p level variant) 185364 (by decide) size)

end
end Frodo.Security.SeedOnly.Wire
