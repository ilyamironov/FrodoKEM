import PulseMount
import DispatchAdaptiveRows
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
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
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

def action (h : Tape p) (T : Table p) (q : ℕ) (v : Pulse.Output p w u) :=
  (Pulse.meaning (Stage.context z h T) T (splitTape p h).1 (Stage.blank p) v).eval
    (Stage.empty p w) (2*q)

def Leaf (q k limit : ℕ) (v : Pulse.Output p w u) : Prop :=
  ∃ gs : List (Local (Header p) (rawWidth p w q k)), gs.length ≤ limit ∧
    ∀ h T, Along (rawFrame h T w q k) (action z h T q v) (exec gs)

theorem Leaf.mono {a b : ℕ} {v : Pulse.Output p w u} (ok : Leaf z q k a v) (le : a ≤ b) :
    Leaf z q k b v := by
  obtain ⟨gs,bnd,good⟩ := ok
  exact ⟨gs,bnd.trans le,good⟩

theorem idle (v : Pulse.Output p w u) (limit : ℕ)
    (ok : ∀ h T, action z h T q v = LinearIsometryEquiv.refl ℂ _) :
    Leaf z q k limit v := by
  refine ⟨[],Nat.zero_le _,fun h T => ?_⟩
  rw [ok]
  exact fun _ _ eq => eq

def Library (w q k limit : ℕ) := ∀ v : Choice p w u q, Leaf z q k limit (decode v)

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
