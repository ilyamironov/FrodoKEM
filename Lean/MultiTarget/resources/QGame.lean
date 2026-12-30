import QAdaptive
import UniformExecution

/-! Equality at each CPA challenge bit and every amplification depth.
The target here is the reversible reference controller. The statement
makes no gate-generation assertion for its abstract instructions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
open Games Rewind SHAKEMatrix
open Frodo.Security.SeedOnly.Wire
open QuantumDecapInstrument.Sequence
variable {users work : ℕ → ℕ} (a : Family p users work) (n : ℕ)
variable [NeZero (users n)]
open GHS25.Selector.Shift (Law)
variable [LinearOrder (Derive p)] (base : Ietf.Primitives) (cap : ℕ) [NeZero cap]

def branch (mode : Public.Mode) (b : Bool) : ℝ :=
  Hybrid.win (Public.branch (plainKeys p base (users n) cap) (plainEnc p base)
    (resample (Signed.adversary (test a n base cap) mode)) b)

theorem branch_eq (mode : Public.Mode) (b : Bool) :
    let q := a.uniform.time n
    branch a n base cap mode b =
      publicCPABranch base (a.strategy n) cap q q q (a.fit n) mode b := by
  unfold branch
  rw [test_eq]
  rfl

variable {X : Type} [Fintype X] (μ : Law X) (family : X → Ietf.Primitives)

def advantage (mode : Public.Mode) :=
  |μ.avg fun x => branch a n (family x) cap mode true - branch a n (family x) cap mode false|

theorem advantage_eq :
    let q := a.uniform.time n
    advantage a n cap μ family =
      publicJointCPA μ family (fun _ => a.strategy n) cap q q q (fun _ => a.fit n) := by
  funext mode
  simp only [advantage,branch_eq,publicJointCPA,publicDifference]

variable [Fintype (Setup p (users n))]

theorem compiledCCA (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ family (fun _ => a.strategy n) cap
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let q := unaryValue a.boundGen n
    let L := 2^logWindow (q+q)
    publicJointAdv μ family (fun _ => a.fromMachine n) cap ≤
      publicLoss μ p family (users n) cap q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
        δ (advantage a n cap μ family) := by
  rw [unaryValue_eq,a.fromMachine_eq,advantage_eq]
  exact publicCCA_joint μ family (fun _ => a.strategy n) cap _ _ _ (fun _ => a.fit n)
    large _ _ (window_valid _) δ fail

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
