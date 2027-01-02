import ReaderOrdinal
import ReaderClamp
import PulseOrdinalGen
import StreamPacket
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
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus

/-! Decode an arbitrary branch number on the work tape. Zero and
out-of-range positions both select absence. The proof targets the
same equivalence that constructs the physical gate list. -/
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  {j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
  (index : Counter (packetInput p U C true) d j)

def book (p : Profile) (W U : ℕ → ℕ) (n : ℕ) :=
  Radix.code p (W n) (U n)

def positions (n : ℕ) := 4*a.uniform.time n+1

def locate :
    Radix.Address (packetInput p U C true) d (book p W U) (positions a) j :=
  Radix.address _ _ index
    ((Counter.unary (Pulse.codeOrdinals p (UnaryPlan.ofUniform a.widthGen)
      (UnaryPlan.ofUniform sz.users)).uniform 1).congr (by intros; rw [one_mul]))
    ((Counter.unary a.boundGen 4).add (Counter.const 1))

theorem located (p : Profile) (w u q i : ℕ) :
    Radix.entry (fun _ => Radix.code p w u) (fun _ => 4*q+1) 0 i =
      chooseAt p w u q i := by
  unfold Radix.entry chooseAt
  split <;> rfl

theorem actual (n i : ℕ) :
    Radix.entry (book p W U) (positions a) n i =
      chooseAt p (W n) (U n) (a.uniform.time n) i :=
  located p (W n) (U n) (a.uniform.time n) i

def flag : Read (packetInput p U C true) d (fun n x r =>
    (chooseAt p (W n) (U n) (a.uniform.time n) (j n x r)).isSome) :=
  (locate a sz index).present.congr (by intros; rw [actual] <;> rfl)

def instructionNumber : Radix.Digit (packetInput p U C true) d (book p W U) (fun n x r =>
    (chooseAt p (W n) (U n) (a.uniform.time n) (j n x r)).map Prod.fst) :=
  ⟨(locate a sz index).code.counter.congr (by intros; rw [actual] <;> rfl)⟩

def recordNumber : Counter (packetInput p U C true) d (fun n x r =>
    ((chooseAt p (W n) (U n) (a.uniform.time n) (j n x r)).map (fun z => z.2.val)).getD 0) :=
  (locate a sz index).record.congr (by intros; rw [actual] <;> rfl)

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
