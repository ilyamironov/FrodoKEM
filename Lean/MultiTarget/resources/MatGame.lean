import MatAdaptive
import MatMuxCost
import UniformCCA

/-! The charged script in the joint bound includes every cache read,
the forward and reverse probes, and the middle decision. The price of
a fixed block is not an elementary gate count. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell
open Wire Games
open GHS25.Selector.Shift (Law)

variable {users work : ℕ → ℕ} [LinearOrder (Derive p)]
  (f : Source.Family p users work) (n : ℕ) [NeZero (users n)]
  (cap : ℕ) [NeZero cap]

def compiled (A : Oracle p) :=
  Assembly.emit (build f n cap A) (probes f n)

theorem registered_only (A B : Oracle p) (z : (Wire.PublicData p (users n) cap))
    (agree : ∀ i, A (z.keys i).seedA = B (z.keys i).seedA) :
    compiled f n cap A z = compiled f n cap B z := by
  have eq : registered A z.keys = registered B z.keys := funext agree
  unfold compiled Assembly.emit build generate
  rw [Port.fill_clean,Port.fill_clean,eq]

theorem charges (A : Oracle p) (z : (Wire.PublicData p (users n) cap)) (v x y : ℕ) :
    (Port.fill A z.keys).gates = users n * p.n * rowPrice p ∧
    (compiled f n cap A z).program.weighted v x y =
      Fintype.card (Shared.Address p)*x + Fintype.card (Figure5QuantumCPA.Addr p)*v +
        (10*probes f n + 9)*y :=
  ⟨(Port.fill_cost _ _).1, Loader.script_weight _ _ v x y⟩

theorem compiled_calls (A : Oracle p) (z : (Wire.PublicData p (users n) cap)) :
    (compiled f n cap A z).program.calls = Fintype.card (Figure5QuantumCPA.Addr p) :=
  Loader.script_calls _ _

theorem compiled_implements (base : Ietf.Primitives) :
    Shared.Implements (fullMachine (compiled f n cap (ofBase p base))) base
      (f.strategy n) (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  Assembly.assembled _ _ _ _ _ _ _ (assembled_refines f n cap base).parts

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)

theorem compiled_advantage :
    shortJoint μ base (fun x => compiled f n cap (ofBase p (base x)))
      (Fintype.card (Figure5QuantumCPA.Addr p)) =
    publicJointCPA μ base (fun _ => f.strategy n) cap (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (fun _ => f.fit n) :=
  shortJoint_eq μ base _ _ _ _ _ _ _ (fun x z => (compiled_calls f n cap (ofBase p (base x)) z).le)
    (fun x => compiled_implements f n cap (base x))

variable [Fintype (Setup p (users n))]

theorem assemblyCCA (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => f.strategy n) cap (f.uniform.time n) (f.uniform.time n) (f.uniform.time n)
      (fun _ => f.fit n) ≤ δ) :
    let L := 2^logWindow (probes f n)
    publicJointAdv μ base (fun _ => f.strategy n) cap ≤
      publicLoss μ p base (users n) cap (f.uniform.time n) (f.uniform.time n) L
        (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun x => compiled f n cap (ofBase p (base x)))
          (Fintype.card (Figure5QuantumCPA.Addr p))) := by
  intro L
  rw [compiled_advantage]
  exact publicCCA_joint μ base _ cap (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) _ large L
    (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
    (window_valid (probes f n)) δ fail
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
