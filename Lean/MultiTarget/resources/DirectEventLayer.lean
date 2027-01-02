import DirectEventWrite

/-! One straight-line Boolean layer per adaptive opcode. The row guards
are disjoint on live states. Halted states, including early marks and
aborts, propagate unchanged. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open NormalForm.BitCircuit
variable {k d : ℕ}

def hold : Cell p w u c k → Formula p w u c (k+1)
  | .port a => .var (.port a)
  | .halted z => .var (.halted z)
  | _ => .bit false

variable [NeZero u]

def sendBit (op : Opcode p) (i : Cell p w u c k) : Formula p w u c (k+1) :=
  either (hold i)
    (anyOf (fun z : Key p w u c => both (guard op z) (cell op z.1 i (action op z))))

theorem hold_size (i : Cell p w u c k) : (hold i).size = 0 := by cases i <;> rfl

theorem sendBit_size (op : Opcode p) (i : Cell p w u c k) :
    (sendBit op i).size ≤ Fintype.card (Key p w u c)*11+1 := by
  let f := fun z : Key p w u c => both (guard op z) (cell op z.1 i (action op z))
  have h (z : Key p w u c) : (f z).size ≤ 10 := by
    have h1 := guard_size (k:=k+1) op z
    have h2 := cell_size op z.1 i (action op z)
    simp only [f,both,Expr.size]
    omega
  simp only [sendBit,either,Expr.size,hold_size,zero_add,add_zero]
  exact Nat.add_le_add_right (any_size _ h) _

theorem sendBit_eval (V : View p u c) (bits : PortBit p w u c → Bool) (ok : Staged V bits)
    (op : Opcode p) (z : Status p w u c) (i : Cell p w u c k) :
    (sendBit op i).eval (value bits z) = value bits (advance V op z) i := by
  apply Bool.eq_iff_iff.mpr
  rw [sendBit,either,Expr.eval,Bool.or_eq_true,any_eval]
  rcases z with ⟨r,s⟩ | x
  · simp only [both,Expr.eval,Bool.and_eq_true,guard_eval bits r s V ok,exists_eq_left']
    rw [show (key V op r s).1 = r from rfl,cell_eval,advance]
    cases e : commit op r s (action op (key V op r s)) <;>
      cases i <;> simp [hold,Expr.eval,value,liveBit,finalBit]
  · simp only [both,Expr.eval,guard_off,advance]
    cases i <;> simp [hold,Expr.eval,value,finalBit]

def circuit : (ops : List (Opcode p)) →
    Net (Cell p w u c ops.length) (Cell p w u c 0)
  | [] => .layer (fun i => .var i)
  | op::xs => .seq (.layer (sendBit op)) (circuit xs)

def evolve (V : View p u c) : List (Opcode p) → Status p w u c → Status p w u c
  | [], z => z
  | op::xs, z => evolve V xs (advance V op z)

theorem evolve_finish (V : View p u c) (ops : List (Opcode p)) (z : Status p w u c) :
    finish (evolve V ops z) = replay V ops z := by
  induction ops generalizing z with
  | nil => rfl
  | cons op xs ih => exact ih _

theorem circuit_eval (V : View p u c) (bits : PortBit p w u c → Bool) (ok : Staged V bits)
    (ops : List (Opcode p)) (z : Status p w u c) :
    (circuit ops).eval (value bits z) = value bits (evolve V ops z) := by
  induction ops generalizing z with
  | nil => rfl
  | cons op xs ih =>
    rw [circuit,Net.eval]
    have h : (Net.layer (sendBit (k:=xs.length) op)).eval (value bits z) =
        value bits (advance V op z) := funext (sendBit_eval V bits ok op z)
    rw [h,evolve,ih]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
