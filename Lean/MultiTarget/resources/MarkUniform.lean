import MarkPrintBound
import MarkReader
import StreamOpcode

/-! A fixed test supplies the logic for one user. The machine expands
the loops from the public number of users and prints the full register
code. The packet instance obtains this number from its unary generator.
The bit bound uses the quadratic expression-size estimate directly. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Uniform
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout (Rank)
open MatrixOracle (Packet serial)
open private MarkPrint.checked_of from MarkPrintBound
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {J : Type} [Fintype J] [Rank J] (p : Profile) (t : Test J)

/-- All legacy instructions, with unary framing and opcode bits. -/
def bitBound (u : ℕ) :=
  MarkPrint.capacity p (u*Fintype.card J) (bound t u)

theorem bits (u : ℕ) :
    (AddressWire.Binary.encode (MarkGate.code p (expression t u) (source u)
      (k:=3*(expression t u).size+2) le_rfl)).length ≤ bitBound p t u := by
  refine (MarkPrint.size_le (I:=fun i => Fin i × J) (n:=fun i => i*Fintype.card J)
    p (expression t) source u).trans ?_
  have h := expression_size t u
  unfold bitBound MarkPrint.capacity AddressWire.Binary.lineCap
  gcongr

omit [Rank J] in
theorem bits_poly {U : ℕ → ℕ} (hu : Poly U) : Poly (fun i => bitBound p t (U i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have earlier := hu.mul (Poly.const (t.matchesRow.size+2))
  have owner := (((Poly.const (t.matchesRow.size + t.ciphertext.size)).add earlier).add three).add one
  have size := ((hu.mul (Poly.const (t.ask.size+1))).add (hu.mul owner)).add one
  have width := (hu.mul (Poly.const (Fintype.card J))).add ((three.mul size).add two)
  have line := three.add (two.mul (((three.mul width).add three).mul (Poly.const (23+2*portWidth p))))
  exact ((Poly.const 78).mul ((two.mul size).add one)).mul line

section
variable {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    (U : ℕ → ℕ) (count : Counter input 0 (fun i _ _ => U i))

private def width : Counter input 0 (fun i _ _ => U i*Fintype.card J) :=
  count.mul (Counter.const (Fintype.card J))

def printer :=
  MarkPrint.printer p (fun i => expression t (U i)) (fun i => source (U i))
    (reader p t U count) (width (J:=J) U count)

def clock :=
  MarkPrint.clock p (fun i => expression t (U i)) (fun i => source (U i))
    (reader p t U count) (width (J:=J) U count)

theorem emitted (i : ℕ) (x : X i) :
    let u := U i
    let k := 3*(expression t u).size+2
    let m := printer p t U count
    let run := m.machine.run i (input i x)
    let raw := (run (m.time i)).output
    m.machine.states + m.time i ≤ clock p t U count i ∧
    (run (m.time i)).state = none ∧
    AddressWire.Binary.parse p (u*Fintype.card J+k) raw =
      some (MarkGate.code p (expression t u) (source u) (k:=k) le_rfl) ∧
    raw.length ≤ min (m.time i) (bitBound p t u) ∧
    ∀ j ≤ m.time i, (run j).space ≤
      MarkPrint.memory i (input i x).length (clock p t U count i) :=
  MarkPrint.checked_of p (printer p t U count) i x (clock p t U count i) _
    (MarkGate.code p (expression t (U i)) (source (U i)) (k:=3*(expression t (U i)).size+2) le_rfl)
    rfl (MarkPrint.clock_bound p (fun i => expression t (U i)) (fun i => source (U i))
      (reader p t U count) (width (J:=J) U count) i) (bits p t (U i))

theorem polynomial {B : ℕ → ℕ} (hu : Poly U) (h : Poly B) :
    Poly (printer p t U count).time ∧ Poly (clock p t U count) ∧
    Poly (fun i => bitBound p t (U i)) ∧
    Poly (fun i => MarkPrint.memory i (B i) (clock p t U count i)) := by
  have a := MarkPrint.polynomial p (fun i => expression t (U i)) (fun i => source (U i))
    (reader p t U count) (width (J:=J) U count) h
  exact ⟨a.1,a.2.1,bits_poly p t hu,a.2.2.2⟩
end

variable {U C : ℕ → ℕ} (sz : Sizes U C)

def users : Counter (packetInput p U C true) 0 (fun i _ _ => U i) :=
  (Counter.unary sz.users 1).congr (by intros; rw [one_mul])

def packetPrinter := printer p t U (users p sz)

def packetClock := clock p t U (users p sz)

def packetSpace (i : ℕ) := MarkPrint.memory i
  (inputSize p (U i) (C i) + U i*(p.n*(p.n*p.d))) (packetClock p t sz i)

theorem packet_output (i : ℕ) (z : Packet p (U i) (C i)) :
    let u := U i
    let m := packetPrinter p t sz
    (m.machine.run i (serial true z) (m.time i)).output =
      AddressWire.Binary.encode (MarkGate.code p (expression t u) (source u)
        (k:=3*(expression t u).size+2) le_rfl) :=
  ((packetPrinter p t sz).generates i z).2

theorem packet_independent (i : ℕ) (z z' : Packet p (U i) (C i)) :
    let m := packetPrinter p t sz
    (m.machine.run i (serial true z) (m.time i)).output =
      (m.machine.run i (serial true z') (m.time i)).output :=
  (packet_output p t sz i z).trans (packet_output p t sz i z').symm

/-- The same printed code for every packet of a given public size. -/
theorem packet_emitted (i : ℕ) (z : Packet p (U i) (C i)) :
    let u := U i
    let k := 3*(expression t u).size+2
    let m := packetPrinter p t sz
    let run := m.machine.run i (serial true z)
    let raw := (run (m.time i)).output
    m.machine.states + m.time i ≤ packetClock p t sz i ∧
    (run (m.time i)).state = none ∧
    AddressWire.Binary.parse p (u*Fintype.card J+k) raw =
      some (MarkGate.code p (expression t u) (source u) (k:=k) le_rfl) ∧
    raw.length ≤ min (m.time i) (bitBound p t u) ∧
    ∀ j ≤ m.time i, (run j).space ≤ packetSpace p t sz i := by
  have a := emitted p t U (users p sz) i z
  refine ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_⟩
  intro j hj
  refine (a.2.2.2.2 j hj).trans ?_
  change MarkPrint.memory i (serial true z).length (packetClock p t sz i) ≤ _
  rw [MatrixOracle.serial_exact]
  exact le_rfl

theorem packet_polynomial :
    Poly (packetPrinter p t sz).time ∧ Poly (packetClock p t sz) ∧
    Poly (fun i => bitBound p t (U i)) ∧ Poly (packetSpace p t sz) :=
  polynomial p t U (users p sz) sz.polynomial.1
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add (sz.polynomial.1.mul (Poly.const _)))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Uniform
