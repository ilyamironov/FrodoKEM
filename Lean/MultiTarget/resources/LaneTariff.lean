import LaneCost

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

open QuantumLimitedBitCost

/-- The local part of the price is independent of the private coin budget. -/
private theorem separate_rate (ops : List (Op p n)) (t : ℕ) :
    AddressWire.charge t (ops.map AddressWire.Instr.legacy) ≤
      ops.length * localRate (portWidth p) + (block ops).weighted (queryWork t (bits p)) 0 0 := by
  induction ops with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have step : g.physical t ≤ localRate (portWidth p) + g.lower.weighted (queryWork t (bits p)) 0 0 := by
      have one : 1 ≤ localRate (portWidth p) := by unfold localRate; omega
      cases g with
      | localGate l => exact (l.price _).1.trans (Nat.le_add_right _ _)
      | privateHash => exact (UniformGate.hash_cost p t).trans (Nat.le_add_left _ _)
      | _ => exact one.trans (Nat.le_add_right _ _)
    rw [List.length_cons,Nat.succ_mul,block,Program.weighted]
    change g.physical t + AddressWire.charge t (gs.map AddressWire.Instr.legacy) ≤ _
    omega

theorem Layout.tariff (L : Layout p m n) (t : ℕ) :
    AddressWire.charge t L.code ≤
      lengthBound p m * localRate (portWidth p) + 4*queryWork t (bits p) := by
  have h := separate_rate L.program t
  have calls := L.weighted (queryWork t (bits p)) 0
  rw [Layout.code,AddressWire.legacy_run,Program.weighted_reserve] at calls
  rw [calls] at h
  have len := L.length_le
  rw [Layout.code,List.length_map] at len
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
