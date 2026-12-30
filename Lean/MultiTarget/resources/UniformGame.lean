import UniformBinary
import UniformRuntime

/-! Both programs in the inequality are evaluated from machine outputs.
The fixed-length random strings are used inside the public CPA game. -/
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
variable (s : Sizes users caps) (a : Source.Family p users work) (b : Schedule p users caps wires)
variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
  [LinearOrder (Derive p)]

variable (n : ℕ) [NeZero (users n)] [NeZero (caps n)] [Fintype (Setup p (users n))]

theorem generatedCCA (ok : Corresponds a b base n)
    (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => a.strategy n) (caps n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (fun _ => a.fit n) ≤ δ) :
    let q := unaryValue a.boundGen n
    let t := q + q
    let L := 2^logWindow t
    let k := pass (unaryValue b.boundGen n)
    let test := b.fromMachine t n
    publicJointAdv μ base (fun _ => a.fromMachine n) (caps n) ≤
      publicLoss μ p base (users n) (caps n) q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
        δ (binaryJoint μ base test k) := by
  rw [unaryValue_eq,unaryValue_eq,a.fromMachine_eq]
  intro q t L k test
  rw [binaryLoss_eq]
  unfold test
  rw [Schedule.fromMachine_eq]
  exact (uniformCCA a b μ base n ok large δ fail).1

/-- A path of the generated source is charged for its actual operations. -/
theorem generatedSource (T : Table p) (pk : Fin (users n) → Pub p) :
    Source.Priced T (a.operations n) ((a.fromMachine n T).play pk) := by
  rw [a.fromMachine_eq]
  exact a.priced n T pk

/-- The description being charged is the output of this run, including
for public inputs of zero probability. -/
def runTime (t n l j : ℕ) (z : PublicData p (users n) (caps n)) :=
  let out := (b.uniform.machine.run n (publicInput z) (unaryValue b.boundGen n)).output
  b.startup n l + rate p t (wires n) + physical (wires n) t (b.bound n l) j out

theorem runTime_eq (t n l j : ℕ) (z : PublicData p (users n) (caps n)) :
    runTime b t n l j z = b.elapsed n t l j z := by
  unfold runTime
  rw [(b.generated n z).2]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate
