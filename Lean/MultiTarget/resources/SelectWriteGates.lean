import MonitorBoardReply
import BitRecordSave

/-! A record transposition with two independent coherent controls. The two
extra scratch bits are reused across all time positions. -/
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

/-- Each block reads an opcode flag and one time bit. Both guards are
inputs to the controlled gate compiler, so neither guard is overwritten. -/
def cell (p : Profile) (f : Format m b) (i : Fin d) :=
  compileAll (compileAll (BitRecord.code (Header p) f i))

def changeRow (f : Format m b) (i : Fin d) (x : Bits m) (v : Fin d → Bits b) :=
  Function.update v i (Equiv.swap (zero b) (render f x) (v i))

def marked (r : Header p) (x : Bits m) (v : Fin d → Bits b) (e t : Bool) :=
  tag e false (tag t false (BitRecord.frame r x v (fun _ => false)))

theorem cell_moves (f : Format m b) (i : Fin d) (r : Header p)
    (x : Bits m) (v : Fin d → Bits b) (e t : Bool) :
    Moves (chain (cell p f i)) (marked r x v e t)
      (marked r x (if e && t then changeRow f i x v else v) e t) := by
  let gs := BitRecord.code (Header p) f i
  have mv : Moves (chain gs) (BitRecord.frame r x v (fun _ => false))
      (BitRecord.frame r x (changeRow f i x v) (fun _ => false)) :=
    BitRecord.action f i r x v
  have idle {I : Type} [Fintype I] (z : I) :
      Moves (LinearIsometryEquiv.refl ℂ (State I)) z z := fun _ => rfl
  cases e
  · exact (idle (tag t false (BitRecord.frame r x v (fun _ => false)))).along (all_ok false (compileAll gs))
  · cases t
    · exact ((idle _).along (all_ok false gs)).along (all_ok true (compileAll gs))
    · exact (mv.along (all_ok true gs)).along (all_ok true (compileAll gs))

theorem cell_price (f : Format m b) (i : Fin d) (p : Profile) :
    (cell p f i).length ≤ 225 * BitRecord.gateBound b ∧
      cost (portWidth p) (cell p f i) ≤ 225 * BitRecord.gateBound b := by
  let gs := BitRecord.code (Header p) f i
  have h := BitRecord.budget_ok (Header p) f i (portWidth p)
  rw [show (225:ℕ) = 15*15 from rfl,Nat.mul_assoc]
  exact ⟨(compileAll_len _).trans (Nat.mul_le_mul_left 15
    ((compileAll_len gs).trans (Nat.mul_le_mul_left 15 h.1))),
    (cost_all _ _).trans (Nat.mul_le_mul_left 15
      ((cost_all _ gs).trans (Nat.mul_le_mul_left 15 h.2)))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
