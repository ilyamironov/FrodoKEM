import PulseClock
import PulseFull
import PulseDiagonal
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
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-! An end-to-end polynomial time bound for the actual size-indexed
schedules. This statement quantifies over a family of printers. -/

abbrev specialized (i : ℕ) := Backend.timed a sz (full p) i

theorem specialized_corresponds {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Corresponds a (specialized a sz i) base i :=
  Backend.timed_correct a sz (full p) base i

theorem specialized_time (L : ℕ → ℕ) (hl : Poly (fun i => 2^L i)) :
    Poly (fun i => MatrixOracle.time sz a (specialized a sz i) L i) := by
  obtain ⟨h,hg,hb⟩ := Backend.timed_clock a sz (full p)
  exact diagonal_time sz a _ h ((full p).lengths a sz).1 hg hb L hl

theorem specialized_limits (L : ℕ → ℕ) (i : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U i) (C i)) (j : Fin (2^L i))
    (seed : PrivateCoins.Coins p ((specialized a sz i).bound i (L i))) :
    let f := specialized a sz i
    setupTime sz a i + f.runTime (probes a i) i (L i) j.val A v ≤ MatrixOracle.time sz a f L i ∧
    setupSpace sz a i + f.allocated i (probes a i) (L i) ≤ MatrixOracle.space sz a f L i := by
  intro f
  rw [MatrixOracle.Schedule.runTime_eq]
  obtain ⟨t,s⟩ := f.limits i (probes a i) (L i) A v j seed
  exact ⟨Nat.add_le_add_left t _,Nat.add_le_add_left s _⟩

theorem specialized_tape (i : ℕ) (v : Packet p (U i) (C i)) :
    let f := specialized a sz i
    f.uniform.machine.emits i (serial true v) (unaryValue f.boundGen i) ((full p).tape a sz i v) := by
  intro f
  rw [unaryValue_eq,← Backend.timed_output a sz (full p) i v]
  exact f.uniform.generates i v

theorem specialized_floor (L : ℕ → ℕ) (i : ℕ) :
    2^i ≤ MatrixOracle.space sz a (specialized a sz i) L i := by
  have h : 2^i ≤ (specialized a sz i).uniform.machine.states :=
    Backend.timed_control a sz (full p) i
  unfold MatrixOracle.space MatrixOracle.Schedule.space MatrixOracle.Schedule.memory
    MatrixOracle.Schedule.bank Uniform.space Machine.space
  omega

open private MatrixOracle.Printed.not_poly_two from MatLength
theorem specialized_space (L : ℕ → ℕ) :
    ¬ Poly (fun i => MatrixOracle.space sz a (specialized a sz i) L i) :=
  fun h => MatrixOracle.Printed.not_poly_two (h.of_le (specialized_floor a sz L))

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
