import RouteCost

/-! Transfer to both game readouts using the parsed structural program. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

open GHS25.Selector.Shift (Law)
variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)

theorem advantage :
    shortJoint μ base (fun x => execute a n cap (ofBase p (base x))) (MatrixOracle.Circuit.privateReads p) =
    publicJointCPA μ base (fun _ => a.strategy n) cap
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) :=
  shortJoint_eq μ base _ _ _ _ _ _ _
    (fun x z => (queryCount a n cap (ofBase p (base x)) z (fun _ => Vector.replicate _ 0)).2.2.le)
    (fun x => implements a n cap (base x))

theorem cca [Fintype (Setup p (users n))] (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => a.strategy n) cap
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let L := 2^logWindow (probes a n)
    publicJointAdv μ base (fun _ => a.strategy n) cap ≤
      publicLoss μ p base (users n) cap (a.uniform.time n) (a.uniform.time n) L
        (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun x => execute a n cap (ofBase p (base x)))
          (MatrixOracle.Circuit.privateReads p)) := by
  intro L
  rw [advantage]
  exact publicCCA_joint μ base _ cap (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) _
    large L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
    (window_valid (probes a n)) δ fail

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
