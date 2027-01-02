import MatMachine
import MatWork
import MatFullGame

/-! Full adaptive monitor using exact controlled one-qubit unitaries.
The program includes the joint layout and its scratch. The proof uses
no assumption on a packet-specific choice of controller columns. -/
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
open Wire Games TwoLevel
open GHS25.Selector.Shift (Law)
variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    [LinearOrder (Derive p)] (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

def machineTarget (p : Profile) (w q : ℕ) :
    Target p w q (Register p (Pulse.width (board p w q))) where
  make V := MachineCode.script (Circuit.expand (Circuit.listing (w:=width p w q) (index p) V))
  correct h T m l P V ts fin ok :=
    ⟨_, MachineCode.script_ok h T _ m _ P (Circuit.split_parts _
      (Circuit.listing_ok (w:=width p w q) (index p) h T l m P V ts fin ok))⟩

def monitor (A : Oracle p) (z : PublicData p (users n) cap) :=
  MachineCode.script (program f n cap
    (z,((Port.fill A z.keys).perm (Port.blank p,empty p (users n))).2))

theorem monitor_refines (base : Ietf.Primitives) :
    Refines (monitor f n cap (ofBase p base)) base (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  generate_refines f n cap (machineTarget p (work n) (f.uniform.time n)) base

theorem monitor_corresponds {Y : Type} (family : Y → Ietf.Primitives) :
    Monitor.Corresponds f family n (monitor f n cap) :=
  fun y => monitor_refines f n cap (family y)

def runMonitor (A : Oracle p) := Assembly.emit (monitor f n cap A) (probes f n)

theorem monitor_implements (base : Ietf.Primitives) :
    Shared.Implements (fullMachine (runMonitor f n cap (ofBase p base))) base (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  Assembly.assembled _ _ _ _ _ _ _ (monitor_refines f n cap base).parts

theorem monitor_reads (A : Oracle p) (z : PublicData p (users n) cap) (v x : ℕ) :
    (runMonitor f n cap A z).program.weighted v x 0 =
      (execute f n cap A z).program.weighted v x 0 :=
  MachineCode.reads _ _ v x

theorem monitor_queries (A : Oracle p) (z : PublicData p (users n) cap) (h : PrivateCoins.Tape p) :
    (Port.fill A z.keys).gates = users n*p.n*rowPrice p ∧
    ((runMonitor f n cap A z).program.lower h).queries = Circuit.expansionReads p ∧
    (runMonitor f n cap A z).program.calls = Circuit.privateReads p := by
  have prev := full_queries f n cap A z h
  rw [Shared.Circuit.queries,Program.weighted_lower,Program.weighted_calls] at prev ⊢
  rw [monitor_reads,monitor_reads]
  exact prev

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)

theorem monitor_advantage :
    shortJoint μ base (fun x => runMonitor f n cap (ofBase p (base x))) (Circuit.privateReads p) =
    publicJointCPA μ base (fun _ => f.strategy n) cap
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (fun _ => f.fit n) :=
  shortJoint_eq μ base _ _ _ _ _ _ _
    (fun x z => (monitor_queries f n cap (ofBase p (base x)) z (fun _ => Vector.replicate _ 0)).2.2.le)
    (fun x => monitor_implements f n cap (base x))

theorem monitorCCA [Fintype (Setup p (users n))] (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => f.strategy n) cap
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (fun _ => f.fit n) ≤ δ) :
    let L := 2^logWindow (probes f n)
    publicJointAdv μ base (fun _ => f.strategy n) cap ≤
      publicLoss μ p base (users n) cap (f.uniform.time n) (f.uniform.time n) L
        (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun x => runMonitor f n cap (ofBase p (base x)))
          (Circuit.privateReads p)) := by
  intro L
  rw [monitor_advantage]
  exact publicCCA_joint μ base _ cap (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) _
    large L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
    (window_valid (probes f n)) δ fail
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
