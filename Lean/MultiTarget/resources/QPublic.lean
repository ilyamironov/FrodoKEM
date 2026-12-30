import QGame
import QSetup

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
namespace BySetup
/-! Public choice of a monitor implementation. The descriptor must be
available before generation and independent of the challenge bit. The
caller supplies one uniform family per descriptor. All equalities are
pointwise in the setup, before taking any signed average. -/

variable {users caps work width : ℕ → ℕ}
variable (a : Source.Family p users work)
variable {X D : Type} [Fintype X] [Fintype D] (μ : Law X) (base : X → Ietf.Primitives)
  (tag : X → D) (b : D → Schedule p users caps width) [LinearOrder (Derive p)]
variable (n : ℕ) [NeZero (users n)] [NeZero (caps n)]

def Matches : Prop :=
  ∀ x, Refines ((b (tag x)).build n) (base x) (a.strategy n)
    (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (a.fit n)

def win (x : X) (mode : Public.Mode) (bit : Bool) :=
  let t := probes a n
  let g := b (tag x)
  let l := Nat.clog 2 (Meter.draws mode)
  let k := pass (unaryValue g.boundGen n)
  let D := drawTest (binaryGuess (g.fromMachine t n) k l) mode
  Hybrid.win (Public.branch (plainKeys p (base x) (users n) (caps n))
    (plainEnc p (base x)) D bit)

def advantage (mode : Public.Mode) :=
  |μ.avg fun x => win a base tag b n x mode true - win a base tag b n x mode false|

theorem win_eq (ok : Matches a base tag b n) (x : X) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) (bit : Bool) :
    win a base tag b n x mode bit =
      Source.Adaptive.branch a n (base x) (caps n) mode bit := by
  unfold win
  rw [h, Nat.clog_pow 2 _ (by decide)]
  dsimp only
  rw [unaryValue_eq,Schedule.fromMachine_eq,binaryTest_eq _ _ l mode h]
  rw [Source.Adaptive.branch_eq]
  exact (short_eq _ _ ((b (tag x)).calls (probes a n) n) (base x) mode bit).trans
    (Shared.branch_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts) mode bit)

theorem joint_eq (ok : Matches a base tag b n) (mode : Public.Mode)
    (l : ℕ) (h : Meter.draws mode = 2^l) :
    advantage a μ base tag b n mode = Source.Adaptive.advantage a n (caps n) μ base mode := by
  simp only [advantage,Source.Adaptive.advantage,fun x => win_eq a base tag b n ok x mode l h]

variable [Fintype (Setup p (users n))]

theorem cca (ok : Matches a base tag b n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let q := unaryValue a.boundGen n
    let L := 2^logWindow (q+q)
    publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
      publicLoss μ p base (users n) (caps n) q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
        δ (advantage a μ base tag b n) := by
  have h := Source.Adaptive.compiledCCA a n (caps n) μ base large δ fail
  intro q L
  unfold publicLoss Transport.price
  rw [joint_eq a μ base tag b n ok .once 0 rfl,
    joint_eq a μ base tag b n ok (.amplified _ _) (logWindow (q+q)) rfl]
  exact h

end BySetup
end
end Frodo.Security.SeedOnly.UniformGate
