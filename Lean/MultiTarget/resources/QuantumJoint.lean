import QuantumWire
import PublicJoint

/-!
Use the priced adversary in the signed, joint CPA experiment.
The rate card and resource bounds are fixed before the public draw.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind Rewind.Meter
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5600
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {X : Type} [Fintype X] (μ : Law X)
    {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)] (base : X → Ietf.Primitives)
    (A : X → Table p → Parallel.Strategy p W n u) (c D Q d : ℕ) [NeZero c]
    (fit : ∀ x T pk, Parallel.Fits ((A x T).play pk) D Q d)
    (f : Front) (r : Rates) (aux b : ℕ)
    (obs : ∀ x T pk, observes ((A x T).play pk) b)

def pricedBranch (x : X) (mode : Public.Mode) (bit : Bool) :=
  Hybrid.win (Public.branch (plainKeys p (base x) u c) (plainEnc p (base x))
    (priced (base x) (A x) c D Q d (fit x) X f r aux b (obs x) mode) bit)

def pricedJointCPA (mode : Public.Mode) : ℝ :=
  |μ.avg (fun x => pricedBranch base A c D Q d fit f r aux b obs x mode true -
    pricedBranch base A c D Q d fit f r aux b obs x mode false)|

theorem pricedBranch_eq (x : X) (mode : Public.Mode) (bit : Bool) :
    pricedBranch base A c D Q d fit f r aux b obs x mode bit =
      publicCPABranch (base x) (A x) c D Q d (fit x) mode bit := by
  unfold pricedBranch
  rw [priced_eq]
  rfl

theorem pricedJointCPA_eq :
    pricedJointCPA μ base A c D Q d fit f r aux b obs =
      publicJointCPA μ base A c D Q d fit := by
  funext mode
  simp only [pricedJointCPA, pricedBranch_eq, publicJointCPA, publicDifference]

variable [Fintype (Setup p u)]

/-- The two occurrences of CPA advantage in publicLoss use the measured
algorithm. In particular neither cost nor advantage chooses a different
procedure after seeing the private inputs or the hidden bit. -/
theorem publicCCA_resources (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2)
    (δ : ℝ) (hδ : publicJointFail μ base A c D Q d fit ≤ δ)
    (observations : {k : ℕ // ∀ x T pk, observes ((A x T).play pk) k} :=
      ⟨observationBudget A, observationBudget_bound A⟩) :
    publicJointAdv μ base A c ≤ publicLoss μ p base u c Q d L hL δ
      (pricedJointCPA μ base A c D Q d fit f r aux observations.val observations.property) ∧
    ∀ x (v : GHS5.Slot u c → Rich p),
      Accounted (planAt (base x) (A x) c D Q d (fit x) v) X (Table p) (Fin u) (Pub p) f r aux
        (publicTest (base x) (A x) c D Q d (fit x) v) := by
  refine ⟨?_, fun x v => plan_accounted (base x) (A x) c D Q d (fit x) X f r aux v⟩
  rw [pricedJointCPA_eq]
  exact publicCCA_joint μ base A c D Q d fit large L hL size δ hδ

end
end Frodo.Security.SeedOnly.Wire
