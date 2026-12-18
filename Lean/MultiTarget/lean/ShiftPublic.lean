import ShiftColumn
import ShiftCertificate
import PublicEnd

/-! Public (including coherent) noise access. The statistical and computational
branches concern the same selector in the same game. Reuse only the public
sampling identities and shared-table transfer from the existing reduction. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Algebraic Figure5Profile Figure5Expansion Figure5Matching
open Figure5QuantumCPA Figure5MeasuredMulti
open Frodo.Ietf (Bytes Primitives)
open Frodo.KEM (Profile)
open GHS25.Selector
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (matrixSetup columnGap)
open GHS25.Selector.Seed (IsSelection)
open private fresh_score_risk from PublicDLWE
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 10000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u : ℕ} [NeZero u]
    {H S : Type} [Fintype H] [Fintype S] [DecidableEq S]
    (μ : Law H) (h : H → Bytes 16 → S)
    (base : MatrixWorld p H S → Primitives)
    (gen : ∀ x z, design p (base x) z = x.2 (h x.1 z))
    (w : MatrixWorld p H S → Weight p u)
    (ok : ∀ x T pk g fb, IsSelection (w x T pk g fb))

local notation "Ω" => matrixSetup μ S (Mat p.d p.n p.n)

/-- Absolute advantage on one ordinary column. The simulation, G₁ and fallback
coins, target location and the other seven columns are inside the test. -/
def oneShiftGap (ν : Law (Residue p.d)) : ℝ :=
  columnGap (wordLaw p) (OneShift.test μ h (publicRule base w ok) (wordLaw p) ν)

variable (F : OneShift.Parameters (Residue p.d))
local notation "gap₁" => oneShiftGap μ h base w ok (OneShift.Parameters.ν F)

include gen in
theorem publicFresh_oneShift :
    (Ω).avg (fun x => freshScore (displayed p (base x)) (bufferRate p) (selPublic (w x))) ≤
      F.price (wordLaw p) u (OneShift.entry p) gap₁ := by
  refine le_trans (le_of_eq ?_) (OneShift.selected_rate μ h (publicRule base w ok)
    (wordLaw p) p.b (wordLaw_symm p) F)
  apply congrArg (Ω).avg
  funext x
  rw [fresh_score_risk (base x) (w x) (ok x), show design p (base x) =
      (fun z => x.2 (h x.1 z)) from funext (gen x)]
  rfl

variable [Fintype (Setup p u)] {b : ℕ} {B : ℝ}

include gen in
theorem publicSelection_oneShift (room : Fin u ↪ Seed p)
    (budget : ∀ x, CoherentAccess (w x) b) (noise : FreshMax p u B) :
    (Ω).avg (fun x => publicSelFail (base x) (publicInduced (w x) (ok x))) ≤
      min (publicWorst p u) (F.price (wordLaw p) u (OneShift.entry p) gap₁ +
        coherentCorrection p u b B) := by
  apply le_min
  · exact ((Ω).avg_mono (fun x => publicSelFail_le_worst (base x)
      (publicInduced (w x) (ok x)))).trans_eq ((Ω).avg_const _)
  · have each (x) : publicSelFail (base x) (publicInduced (w x) (ok x)) ≤
        freshScore (displayed p (base x)) (bufferRate p) (selPublic (w x)) +
        coherentCorrection p u b B := by
      rw [publicGame_eq (base x) 1 (w x) (ok x)]
      exact coherent_score_bridge (base x) 1 room (w x) (ok x) (budget x) noise
    apply ((Ω).avg_mono each).trans
    rw [publicAvgAdd,Law.avg_const]
    exact add_le_add (publicFresh_oneShift μ h base gen w ok F) le_rfl

include gen in
/-- Section 5, with arbitrary message choice, abstention, and a single shift. -/
theorem publicMessage_oneShift (s : MatrixWorld p H S → PublicMessageSelection p u)
    (room : Fin u ↪ Seed p) (budget : ∀ x, CoherentAccess (s x).user.weights b)
    (noise : FreshMax p u B) :
    (Ω).avg (fun x => publicSelFailMessage (base x) (s x)) ≤
      min (publicWorst p u) (F.price (wordLaw p) u (OneShift.entry p)
        (oneShiftGap μ h base (fun x => (s x).user.weights)
          (fun x => (s x).user.weight_valid) F.ν) + coherentCorrection p u b B) := by
  apply le_trans _ (publicSelection_oneShift μ h base gen (fun x => (s x).user.weights)
    (fun x => (s x).user.weight_valid) F room budget noise)
  apply (Ω).avg_mono
  intro x
  rw [publicSelFailMessage_eq, publicGame_eq (base x) 1, publicSelFail_eq (base x) 1 (s x).user]

include gen in
/-- The short proof, including the transfer from the public table. No DP
certificate, moment ceiling, or external worst-user estimate is needed.
Use the union bound for the transfer and the actual one-shift gap. -/
theorem publicMessage_chernoff (s : MatrixWorld p H S → PublicMessageSelection p u)
    (room : Fin u ↪ Seed p) (budget : ∀ x, CoherentAccess (s x).user.weights b) :
    let ε := oneShiftGap μ h base (fun x => (s x).user.weights)
      (fun x => (s x).user.weight_valid) (OneShift.shiftLaw p)
    (Ω).avg (fun x => publicSelFailMessage (base x) (s x)) ≤
      min (publicWorst p u)
        ((OneShift.markov p).coeff (wordLaw p) u (p.n+p.n) *
          (1 + 2*(u:ℝ)*ε) ^ (1 - (OneShift.order p : ℝ)⁻¹) +
          coherentCorrection p u b ((u:ℝ) * table4 p)) := by
  have bound := publicMessage_oneShift μ h base gen (OneShift.markov p) s room budget
    (freshMax_union p u)
  rw [OneShift.Parameters.price, OneShift.markov_excess, zero_add] at bound
  exact bound

section Source
variable {n : ℕ} {W : Type} [Fintype W] [LinearOrder (Derive p)]
    (A : MatrixWorld p H S → Table p → Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c] (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    (reads : ∀ x, SourceCounted (A x) b)

def oneShiftChooserGap (ν : Law (Residue p.d)) : ℝ :=
  oneShiftGap μ h base (fun x => publicPick (base x) (A x) c Q)
    (fun x => publicPick_valid (base x) (A x) c D Q d (fit x)) ν

local notation "failure" => min (publicWorst p u) (OneShift.Parameters.price F (wordLaw p) u
  (OneShift.entry p) (oneShiftChooserGap μ h base A c D Q d fit (OneShift.Parameters.ν F)) +
  coherentCorrection p u b B)

omit [NeZero c] in
include gen reads in
theorem publicChooser_oneShift (room : Fin u ↪ Seed p) (noise : FreshMax p u B) :
    publicJointFail (Ω) base A c D Q d fit ≤ failure :=
  publicSelection_oneShift μ h base gen _ _ F room
    (fun x => publicPick_coherentAccess (base x) (A x) c Q ((reads x).compile c)) noise

include gen reads in
/-- The bound on the induced selector comes from the original source program.
Both modes use the same shifted test, regardless of the amplification length. -/
theorem publicCCA_oneShift (room : Fin u ↪ Seed p) (noise : FreshMax p u B)
    (large : 4 ≤ Fintype.card (Seed p)) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    publicJointAdv (Ω) base A c ≤ publicLoss (Ω) p base u c Q d L hL failure
      (publicJointCPA (Ω) base A c D Q d fit) :=
  publicCCA_joint (Ω) base A c D Q d fit large L hL size _
    (publicChooser_oneShift μ h base gen F A c D Q d fit reads room noise)
end Source
end
end Frodo.Security.SeedOnly.Wire
