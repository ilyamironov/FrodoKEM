import CoherentGuardWide
import StructControlBase
import DispatchAdaptiveMeaning

/-! Direct work and expansion steps for the pulse interpreter. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open WidePort.Sparse.Turn (plan)
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance


namespace Direct

open Source Source.Adaptive Source.Adaptive.Readout
open Figure5MeasuredMulti Figure5MixtureSecurity Games
variable {u c : ℕ}

def gateStep (d : ℕ) (g : Local (Frame p) (w+1)) : Step p w d :=
  ⟨[.cmd (Structural.Control.cmd g)],false⟩

def expandStep (p : Profile) (w d : ℕ) : Step p w d :=
  ⟨[.cmd (.basic .expand)],false⟩

theorem gateStep_size (d : ℕ) (l : Local (Frame p) (w+1)) :
    (gateStep d l).commands.length = 1 := rfl

theorem expandStep_size (p : Profile) (w d : ℕ) :
    (expandStep p w d).commands.length = 1 := rfl

theorem gateStep_eq (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)
    (h : PrivateCoins.Tape p) (d j : ℕ) (l : Local (Frame p) (w+1)) :
    BitSparse.Packed.meaning w h T (gateStep d l) =
      (Pulse.meaning V T g b (some (.gate l,j))).eval (Physical.emptyEntry p w) d := by
  cases l <;> rfl

theorem expandStep_eq (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)
    (h : PrivateCoins.Tape p) (w d j : ℕ) :
    BitSparse.Packed.meaning w h T (expandStep p w d) =
      (Pulse.meaning V T g b (some (.expand,j))).eval (Physical.emptyEntry p w) d := by
  rfl

end Direct
end Common
end
end Frodo.Security.SeedOnly.UniformGate.Wide
