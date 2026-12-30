import UniformCCA

/-! The actual binary tests in the one-pass and amplified terms of
the public CCA bound. A power-of-two window admits a fixed bit budget. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open GHS25.Selector.Shift (Law)
open UniformCircuit
variable {users caps work wires : ℕ → ℕ}
variable {X I : Type} [Fintype X] [Fintype I] (μ : Law X) (base : X → Ietf.Primitives)
  {u c : ℕ} [NeZero u] [NeZero c]
  (test : PublicData p u c → OracleMonitor p I) (k : ℕ)

/-- Use only the two windows evaluated by publicLoss. In each case the
number of coefficients is determined by the worst permissible draw. -/
def binaryJoint (mode : Public.Mode) :=
  let l := Nat.clog 2 (Meter.draws mode)
  let D := drawTest (binaryGuess test k l) mode
  let win := fun x bit => Hybrid.win (Public.branch (plainKeys p (base x) u c)
    (plainEnc p (base x)) D bit)
  |μ.avg fun x => win x true - win x false|

theorem binaryJoint_eq (mode : Public.Mode) (l : ℕ) (h : Meter.draws mode = 2^l) :
    binaryJoint μ base test k mode = shortJoint μ base (fun _ => test) k mode := by
  unfold binaryJoint
  rw [h, Nat.clog_pow 2 _ (by decide)]
  dsimp only
  rw [binaryTest_eq test k l mode h]
  rfl

theorem binaryLoss_eq (Q d l : ℕ) (pos : 1 ≤ 2^l) (δ : ℝ) :
    publicLoss μ p base u c Q d (2^l) pos δ (binaryJoint μ base test k) =
    publicLoss μ p base u c Q d (2^l) pos δ (shortJoint μ base (fun _ => test) k) := by
  unfold publicLoss Transport.price
  rw [binaryJoint_eq μ base test k .once 0 rfl,
    binaryJoint_eq μ base test k (.amplified _ pos) l rfl]

end
end Frodo.Security.SeedOnly.UniformGate
