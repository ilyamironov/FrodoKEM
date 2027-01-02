import WideReadFront

/-! Primitive tariff of both retained front-end blocks at arbitrary
placements. Neither is run in reverse after the detector. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}
open Structural.Control StructPort.Route

variable (d : Rack p w u c q k n) (z : Packet p u c)
    [NeZero u] (idx : Option ℕ) (ops : List (Opcode p)) (limit : ops.length ≤ q)

theorem controller_cost (limit : ops.length ≤ q) (t : ℕ) :
    blockPhysical t (ctrlOps d z idx ops limit) ≤ Packed.totalTime p w u c q + 1 :=
  Packed.primitives _ _ _ _ _ _ limit t

theorem transform_cost (t : ℕ) :
    blockPhysical t (trOps d z) ≤ 6*Shadow.totalSize p u c+2 := by
  have len := (transform z w q k).length (transformLayout d z) (Header p)
  erw [Bennett.Formula.device_gates,Shadow.total_nodes] at len
  rw [trOps,physical_eq,price_eq ((transform z w q k).plain (transformLayout d z) _)]
  exact Nat.succ_le_succ len

theorem controller_length (limit : ops.length ≤ q) :
    (ctrlOps d z idx ops limit).length ≤ Packed.totalTime p w u c q := by
  rw [ctrlOps,Packed.gates,List.length_map]
  exact ((control z idx ops w q).length _ _).trans
    (Packed.controller_cost (Packed.rows z) (Physical.emptyEntry p w) idx (2*q) ops limit).1

theorem transform_length :
    (trOps d z).length ≤ 6*Shadow.totalSize p u c+1 := by
  have len := (transform z w q k).length (transformLayout d z) (Header p)
  erw [Bennett.Formula.device_gates,Shadow.total_nodes] at len
  rw [trOps,List.length_map]
  exact len

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
