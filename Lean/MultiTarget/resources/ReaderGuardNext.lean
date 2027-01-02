import ReaderGuardTerminal

/-! The clock update depends on four unary ordinals. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

structure NextAt (p : Profile) (U W C : ℕ → ℕ) (a : Source.Family p U W)
    (op : Source.Opcode p) (d : ℕ) (branch dst key time : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ) where
  bit : ∀ n, Packet p (U n) (C n) → List ℕ → Bool
  reader : Read (packetInput p U C true) d bit
  eq : ∀ n x r (j : Option (Pulse.Time (4*a.uniform.time n)))
    (z : Key p (W n) (U n) (C n)) (t : Pulse.Time (4*a.uniform.time n)),
    dst n x r = Rank.position j → key n x r = Rank.position z → time n x r = Rank.position t →
    bit n x r = Pulse.next (predicate p (W n) (U n) (a.uniform.time n) (branch n x r)) op z t j

variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W)

abbrev NextReader (C : ℕ → ℕ) (op : Source.Opcode p) :=
  ∀ {d : ℕ} {branch dst key time : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ},
    Counter (packetInput p U C true) d branch → Counter (packetInput p U C true) d dst →
    Counter (packetInput p U C true) d key → Counter (packetInput p U C true) d time →
    NextAt p U W C a op d branch dst key time

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
