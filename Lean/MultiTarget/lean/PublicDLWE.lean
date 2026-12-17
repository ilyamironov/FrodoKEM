import StandardDLWE
import PublicAverage
import PublicTGame
import CoherentTransfer
import SelTransfer640Column

/-!
Public-key selection from the normal-form DLWE experiment of Definition 14.
We average first over the public matrix setup. Only the independent-noise
term is multiplied by the single DLWE advantage. The cost of sharing T is
added once. The selector may make coherent calls to the key domain.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Algebraic Figure5Profile Figure5Expansion Figure5Matching
open Frodo.Ietf (Bytes Primitives)
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo
open GHS25.Selector.Seed (IsSelection)
open private buffer_law seed_law from Selector.FigureFresh
open scoped Classical GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 10000
set_option warn.classDefReducibility false
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {p : Profile} {u : ℕ}

/-- Couple the unmodified buffer game to one column experiment. This is
an equality of selected rates, before any union bound on decoded entries. -/
private theorem fresh_score_risk (base : Primitives) (w : Weight p u)
    (ok : ∀ T pk g fb, IsSelection (w T pk g fb)) :
    freshScore (displayed p base) (bufferRate p) (selPublic w) =
      ((pickRule p base u (selPublic w) (sel_valid w ok)).experiment
        (design p base) (wordLaw p)).risk (GHS25.Selector.Shift.Frodo.p (wordLaw p) p.b) := by
  let E := (pickRule p base u (selPublic w) (sel_valid w ok)).experiment
        (design p base) (wordLaw p)
  unfold freshScore
  rw [GHS25.Selector.Shift.Experiment.risk, seed_law]
  apply equal_means
  intro z
  refine Eq.trans ?_ (buffer_law (I:=Fin u) ((wordLaw p).iid (Fin (p.n+p.n)))
    (readKey p) (read_law p)
    (fun t => ∑ i, E.choose z (E.columns z t) i *
      GHS25.Selector.Shift.Frodo.p (wordLaw p) p.b t i))
  simp only [rate_eq_key]
  rfl

abbrev MatrixWorld (p : Profile) (H S : Type) := H × (S → Mat p.d p.n p.n)

variable {H S : Type} [Fintype H] [Fintype S] [DecidableEq S]
  (μ : Law H) (h : H → Bytes 16 → S)
  (base : MatrixWorld p H S → Primitives)
  (gen : ∀ x z, design p (base x) z = x.2 (h x.1 z))
  (w : MatrixWorld p H S → Weight p u)
  (ok : ∀ x T pk g fb, IsSelection (w x T pk g fb))
  [NeZero u] {grid : ℕ} (F : FrequencyData p u grid)

/-- One reduction for the whole setup and frequency mixture. -/
def publicRule (x : MatrixWorld p H S) : PublicRule p u :=
  pickRule p (base x) u (selPublic (w x)) (sel_valid (w x) (ok x))

def publicGap : ℝ :=
  columnGap (wordLaw p) (nfDistinguisher μ h (publicRule base w ok) F)

local notation "Ω" => matrixSetup μ S (Mat p.d p.n p.n)

include gen in
theorem publicFresh_nfDLWE :
    (Ω).avg (fun x => freshScore (displayed p (base x)) (bufferRate p) (selPublic (w x))) ≤
      (1 + 2 * (u:ℝ) * publicGap μ h base w ok F) * (F.estimate p.n).delta := by
  have ans := selected_rate_nfDLWE μ h (publicRule base w ok) F
  have num : (u:ℝ) = Fintype.card (Fin u) := by simp
  rw [num]
  refine le_trans (le_of_eq ?_) ans
  apply congrArg (Ω).avg
  funext x
  rw [fresh_score_risk (base x) (w x) (ok x), show design p (base x) =
      (fun z => x.2 (h x.1 z)) from funext (gen x)]
  rfl

variable [Fintype (Setup p u)] {b : ℕ} {B : ℝ}

def dlweRate (b : ℕ) (B : ℝ) : ℝ :=
  (1 + 2 * (u:ℝ) * publicGap μ h base w ok F) * (F.estimate p.n).delta +
    coherentCorrection p u b B

include gen in
/-- Equation (4) for one public selection procedure per public setup.
No DLWE hardness estimate is needed for the inequality itself. -/
theorem publicSelection_nfDLWE (room : Fin u ↪ Seed p)
    (budget : ∀ x, CoherentAccess (w x) b) (noise : FreshMax p u B) :
    (Ω).avg (fun x => publicSelFail (base x) (publicInduced (w x) (ok x))) ≤
      min (publicWorst p u) (dlweRate μ h base w ok F b B) := by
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
    exact add_le_add (publicFresh_nfDLWE μ h base gen w ok F) le_rfl

include gen in
/-- The standalone game allows a message of the adversary's choice. -/
theorem publicMessage_nfDLWE (s : MatrixWorld p H S → PublicMessageSelection p u)
    (room : Fin u ↪ Seed p) (budget : ∀ x, CoherentAccess (s x).user.weights b)
    (noise : FreshMax p u B) :
    (Ω).avg (fun x => publicSelFailMessage (base x) (s x)) ≤
      min (publicWorst p u) (dlweRate μ h base (fun x => (s x).user.weights)
        (fun x => (s x).user.weight_valid) F b B) := by
  apply le_trans _ (publicSelection_nfDLWE μ h base gen (fun x => (s x).user.weights)
    (fun x => (s x).user.weight_valid) F room budget noise)
  apply (Ω).avg_mono
  intro x
  rw [publicSelFailMessage_eq, publicGame_eq (base x) 1, publicSelFail_eq (base x) 1 (s x).user]

end
end Frodo.Security.SeedOnly.Wire
