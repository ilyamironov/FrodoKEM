import SelectWriteSweep
import RouteEmbedJoin

/-! Both the physical tariff and the tape length are linear in the
allocated history size. The record block itself issues no queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

namespace Board
variable (B : Board n m b d) (p : Profile) (f : Format m b)

theorem one_cost (i : Fin d) (fee x y : ℕ) :
    (B.one p f i).length ≤ 225 * BitRecord.gateBound b ∧
    AddressWire.charge fee (B.one p f i) ≤ 225 * BitRecord.gateBound b ∧
    (AddressWire.run (B.one p f i)).weighted x y 0 = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [one,List.length_map,UniformGate.Placement.length_lift,List.length_map]
    exact (cell_price f i p).1
  · apply Nat.le_of_succ_le_succ
    change AddressWire.bill fee (B.one p f i) ≤ _+1
    rw [one,AddressWire.legacy_charge,UniformGate.Placement.physical_lift,physical_eq]
    exact Nat.add_le_add_right (cell_price f i p).2 1
  · rw [one,AddressWire.legacy_run,Program.weighted_reserve,UniformGate.Placement.weighted_lift]
    induction cell p f i with
    | nil => rfl
    | cons g gs ih =>
      change 0+(block (gs.map Op.localGate)).weighted x y 0 = 0
      rw [ih]

theorem cost (fee x y : ℕ) :
    (B.program p f).length ≤ d*(225*BitRecord.gateBound b) ∧
    AddressWire.charge fee (B.program p f) ≤ d*(225*BitRecord.gateBound b) ∧
    (AddressWire.run (B.program p f)).weighted x y 0 = 0 := by
  have bound (l : List (Fin d)) :
      (l.flatMap (B.one p f)).length ≤ l.length*(225*BitRecord.gateBound b) ∧
      AddressWire.charge fee (l.flatMap (B.one p f)) ≤ l.length*(225*BitRecord.gateBound b) ∧
      (AddressWire.run (l.flatMap (B.one p f))).weighted x y 0 = 0 := by
    induction l with
    | nil =>
      rw [List.length_nil,Nat.zero_mul]
      exact ⟨le_rfl,le_rfl,rfl⟩
    | cons i l ih =>
      have step := B.one_cost p f i fee x y
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm
        (l.length * _),AddressWire.charge_append,AddressWire.weighted_append,ih.2.2,step.2.2]
      exact ⟨Nat.add_le_add step.1 ih.1, Nat.add_le_add step.2.1 ih.2.1,rfl⟩
  simpa only [program,List.length_finRange] using bound (List.finRange d)

end Board

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
