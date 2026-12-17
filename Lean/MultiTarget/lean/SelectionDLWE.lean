import SelectionMessage
import SelTransfer
import SelTransfer640

/-! From the standalone game to one seeded column. The selector is
arbitrary, need not arise from a KEM, and can depend on the entire
encryption tag. The decision test has its own resource requirements. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Figure5Matching
open Frodo.KEM (Profile)
open GHS25.Selector.Seed (IsSelection)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 660000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6000
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u : ℕ} (s : Selection p u)

def Selection.weights : Weight p u := fun T pk _ _ => s.choose (T .enc) pk

theorem Selection.weight_valid : ∀ T pk g fb, IsSelection (s.weights T pk g fb) :=
  fun T pk _ _ => s.valid (T .enc) pk

theorem Selection.enc_only : ∀ T T' pk g fb i, T .enc = T' .enc →
    s.weights T pk g fb i = s.weights T' pk g fb i :=
  fun _ _ pk _ _ i eq => congrArg (fun E => s.choose E pk i) eq

variable [NeZero u] (base : Ietf.Primitives)
    (level : p.level = .l640) (variant : p.variant = .standard) (hu : u = 2^32)
local notation "f" => selPublic s.weights
local notation "valid" => sel_valid s.weights s.weight_valid

/-- Absolute acceptance gap of the decision procedure specified by
the selector, frequency certificate and fixed matrix generator. -/
def columnGap640 : ℝ :=
  pickGap p base u f valid (frequency640 p level variant u hu)

variable [Fintype (Setup p u)]
local notation "cost" => freshScore (displayed p base) (bufferRate p) f + selCorrection p u

include level variant hu in
theorem selFail_transfer : selFail base s ≤ cost := by
  rw [selFail_eq base 1 s]
  exact sel_score_bridge base 1 (Wire.fit640 p level variant u hu) s.weights s.weight_valid s.enc_only

/-- No assumptions on the gap in this reduction. The empirical correction
and the repeated key-label correction fit within the displayed constant. -/
theorem selFail_dlwe :
    selFail base s ≤ (1 + 2*(u:ℝ)*columnGap640 s base level variant hu) *
      (2:ℝ)^(-(138.352:ℝ)) :=
  (selFail_transfer s base level variant hu).trans
    (pick_bound640 p level variant base u hu f valid)

/-- The same column experiment applies when the selector chooses its message. -/
theorem message_dlwe (S : MessageSelection p u) :
    selFailMessage base S ≤ (1 + 2*(u:ℝ)*columnGap640 S.user base level variant hu) *
      (2:ℝ)^(-(138.352:ℝ)) := by
  rw [selFailMessage_eq]
  exact selFail_dlwe S.user base level variant hu

theorem selFail_strong (gl : columnGap640 s base level variant hu ≤ 1/2^29) :
    selFail base s ≤ (2:ℝ)^(-(134:ℝ)) :=
  (selFail_transfer s base level variant hu).trans (pick134 p level variant base u hu f valid gl)

theorem selFail_weak (gl : columnGap640 s base level variant hu ≤ 1/2^21) :
    selFail base s ≤ (2:ℝ)^(-(126.35:ℝ)) :=
  (selFail_transfer s base level variant hu).trans (pick126 p level variant base u hu f valid gl)

theorem selFail_one_bit (gl : columnGap640 s base level variant hu ≤ 1/2^33) :
    selFail base s ≤ (2:ℝ)^(-(137.352:ℝ)) :=
  (selFail_transfer s base level variant hu).trans (pick137 p level variant base u hu f valid gl)

end
end Frodo.Security.SeedOnly.Wire
