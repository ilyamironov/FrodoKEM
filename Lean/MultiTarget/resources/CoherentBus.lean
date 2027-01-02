import CoherentPins
import CoherentReplayDevice

/-! The actual gate list computes the instruction function used by
dispatch, including on inputs outside the encoded source subspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}

open Packed.Tick (gates controller)
open Hardware QuantumSparseStorage.Reversible Structural.Control StructPort.Route
namespace Pins
variable [NeZero u] (w q k l : ℕ) (le : d ≤ 2*q) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (A : Pass) (i : ℕ)

variable (a : Packed.Tick.Placement (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops n)
    (h : PrivateCoins.Tape p) (T : Table p)
    (x : Register p n) (y : Bus p w q k l)

theorem physical (cleanRoom : ∀ j, x.2 (a.tmp j) = false)
    (wired : x.2 ∘ a.src = signals w q k l le y) :
    Fetch.Pull h T (gates (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops a)
      x (Hardware.add a.dst x (instruction w q k l le z ops A i y)) ∧
    Fetch.Pull h T (daggerBlock (gates (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops a))
      (Hardware.add a.dst x (instruction w q k l le z ops A i y)) x := by
  have eq : Fetch.Pull h T (gates (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops a)
      x (Hardware.add a.dst x (instruction w q k l le z ops A i y)) := by
    intro ψ
    have e := (controller (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops).ok a x cleanRoom ψ
    rw [wired] at e
    rw [gates,block_eq]
    exact e
  refine ⟨eq,?_⟩
  intro ψ
  rw [dagger_run]
  have p₀ := eq
    ((Assembly.gate h T (block (gates (Packed.rows z) (Physical.emptyEntry p w) d (4*q) A i ops a))).symm ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at p₀
  exact p₀.symm

end Pins

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
