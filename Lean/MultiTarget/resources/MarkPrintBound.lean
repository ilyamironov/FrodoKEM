import MarkPrint

/-! The bit cap prices every unary length, operand and legacy payload.
The time bound is a loop in the count-reader clock and the per-record
printer's size and time. Machine space includes finite control, both
tapes and the partial output at every step. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (plan_size)
open AddressWire.Binary (encode parse parse_encode lineCap encode_le)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def capacity (p : Profile) (n s : ℕ) :=
  78*(2*s+1)*lineCap p (n+(3*s+2))

def memory (i b r : ℕ) :=
  (r+1) + 3*(i+b+3+2*r) + (symbolWidth Bool+1)*r

variable {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {I : ℕ → Type} {n : ℕ → ℕ}
    (p : Profile) (e : ∀ i, Expr (I i)) (src : ∀ i, I i → Fin (n i))
    (scan : Reader p e src input 0) (base : Counter input 0 (fun i _ _ => n i))

theorem size_le (i : ℕ) :
    (encode (code p e src i)).length ≤ capacity p (n i) (e i).size :=
  (encode_le _).trans (Nat.mul_le_mul_right _
    (MarkGate.cost p (e i) (src i) (k:=need e i) le_rfl 0 0 0).1)

def bitBound (i : ℕ) := capacity p (base.time i 0) (scan.size.time i 0)

theorem cap_le (i : ℕ) (x : X i) :
    capacity p (n i) (e i).size ≤ bitBound p e src scan base i := by
  have hw := (base.correct (α:=Bool) i x [] [] 0 rfl le_rfl).1
  have hs := (scan.size.correct (α:=Bool) i x [] [] 0 rfl le_rfl).1
  rw [plan_size] at hs
  unfold bitBound capacity lineCap
  gcongr

private theorem checked_of {out : ∀ i, X i → List Bool} {w : ℕ}
    (m : Uniform input out) (i : ℕ) (x : X i) (r b : ℕ)
    (xs : List (AddressWire.Instr p (w+1))) (he : out i x = encode xs)
    (h : m.machine.states + m.time i ≤ r) (hb : (encode xs).length ≤ b) :
    let run := m.machine.run i (input i x)
    let raw := (run (m.time i)).output
    m.machine.states + m.time i ≤ r ∧
    (run (m.time i)).state = none ∧
    AddressWire.Binary.parse p w raw = some xs ∧
    raw.length ≤ min (m.time i) b ∧
    ∀ k ≤ m.time i, (run k).space ≤ memory i (input i x).length r := by
  intro run raw
  have states : m.machine.states ≤ r := (Nat.le_add_right _ _).trans h
  have steps : m.time i ≤ r := (Nat.le_add_left _ _).trans h
  have printed : raw = encode xs := (m.generates i x).2.trans he
  refine ⟨h,(m.generates i x).1,?_,?_,?_⟩
  · rw [printed,parse_encode]
  · rw [printed,← he]
    exact le_min (m.length i x) (he ▸ hb)
  · intro k hk
    refine (m.space_bound i x le_rfl hk).trans ?_
    unfold Uniform.space UniformCircuit.Machine.space memory
    gcongr

theorem checked (i : ℕ) (x : X i) :
    let m := printer p e src scan base
    let r := clock p e src scan base i
    let run := m.machine.run i (input i x)
    let raw := (run (m.time i)).output
    m.machine.states + m.time i ≤ r ∧
    (run (m.time i)).state = none ∧
    AddressWire.Binary.parse p (n i+need e i) raw = some (code p e src i) ∧
    raw.length ≤ min (m.time i) (bitBound p e src scan base i) ∧
    ∀ k ≤ m.time i, (run k).space ≤ memory i (input i x).length r := by
  exact checked_of p (printer p e src scan base) i x _ _ (code p e src i) rfl
    (clock_bound p e src scan base i) ((size_le p e src i).trans (cap_le p e src scan base i x))

theorem polynomial {B : ℕ → ℕ} (h : Poly B) :
    Poly (printer p e src scan base).time ∧
    Poly (clock p e src scan base) ∧
    Poly (bitBound p e src scan base) ∧
    Poly (fun i => memory i (B i) (clock p e src scan base i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have r := clock_poly p e src scan base
  have hs := scan.size.poly (Poly.const 0)
  have hw := (base.poly (Poly.const 0)).add ((three.mul hs).add two)
  have line := three.add (two.mul (((three.mul hw).add three).mul (Poly.const (23+2*portWidth p))))
  have cap := ((Poly.const 78).mul ((two.mul hs).add one)).mul line
  have room := ((r.add one).add (three.mul (((Poly.size.add h).add three).add (two.mul r)))).add
    ((Poly.const (symbolWidth Bool+1)).mul r)
  exact ⟨(printer p e src scan base).polynomial,r,cap,room⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
