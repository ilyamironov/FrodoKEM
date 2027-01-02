import MarkPrintBinary
import ReaderExpr
import MarkGateVerified
import AddressMeter

/-! A finite machine printing the complete mark gate on the canonical
source, scratch and target register. The input width is supplied by a
counter. The exact workspace size is computed from the formula reader. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (fields missing plan plan_size indexedEmit)
open AddressWire.Binary (encode parse parse_encode)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {I : ℕ → Type} {n : ℕ → ℕ}
    (p : Profile) (e : ∀ i, Expr (I i)) (src : ∀ i, I i → Fin (n i))

def need (i : ℕ) := 3*(e i).size+2

def code (i : ℕ) := MarkGate.code p (e i) (src i) (k:=need e i) le_rfl

abbrev Reader (input : ∀ i, X i → List Bool) (d : ℕ) :=
  Formula.Scanned input d (missing p) (fun i _ _ => plan p (fun u => (src i u).val) (e i))

section
variable {d : ℕ} (scan : Reader p e src input d)
    (base : Counter input d (fun i _ _ => n i))

def scratchSize : Counter input d (fun i _ _ => need e i) :=
  (((Counter.const 3).mul scan.size).add (Counter.const 2)).congr
    (by intro i x r _; rw [plan_size,need])

/-- The wider variant also admits a caller-specified scratch bank. -/
def placed {k : ℕ → ℕ} (extra : Counter input d (fun i _ _ => k i))
    (room : ∀ i, need e i ≤ k i) :
    Indexed input d (missing p) (fun i _ _ =>
      (MarkGate.block p (e i) (src i) (room i)).map fields) := by
  let dest := base.add extra
  refine indexedEmit (p:=p) (w:=fun i => n i+k i) (I:=fun i _ _ => I i)
    (src:=fun i _ _ => MarkGate.source (k i) (src i))
    (e:=fun i _ _ => e i) (dst:=fun i _ _ => MarkGate.target (n i) (k i))
    (tmp:=fun i _ _ => MarkGate.scratch (n i) (e i) (room i)) scan dest ?_
  apply (scan.bank base dest).congr
  intro i x r _
  simp only [Formula.bank,plan_size,StructExpr.location]
  split <;> rfl

def indexed : Indexed input d (missing p) (fun i _ _ =>
    (MarkGate.block p (e i) (src i) (k:=need e i) le_rfl).map fields) :=
  placed p e src scan base (scratchSize p e src scan) (fun _ => le_rfl)

def script : Script input d (fun i _ _ => encode (code p e src i)) :=
  emit (w:=fun i => n i + need e i)
    (g:=fun i => MarkGate.block p (e i) (src i) (k:=need e i) le_rfl)
    (indexed p e src scan base)

end

variable (scan : Reader p e src input 0) (base : Counter input 0 (fun i _ _ => n i))

def printer : Uniform input (fun i _ => encode (code p e src i)) :=
  (script p e src scan base).uniform

def clock (i : ℕ) := budget (indexed p e src scan base) i 0

private theorem measure {f : ∀ i, X i → List ℕ → List Bool}
    (s : Script input 0 f) (i : ℕ) :
    s.uniform.machine.states+s.uniform.time i = AddressWire.Print.meter s i 0 := rfl

theorem clock_bound (i : ℕ) :
    let m := printer p e src scan base
    m.machine.states + m.time i ≤ clock p e src scan base i := by
  dsimp only [printer]
  rw [measure,script]
  exact emit_bound (w:=fun i => n i + need e i)
    (g:=fun i => MarkGate.block p (e i) (src i) (k:=need e i) le_rfl)
    (indexed p e src scan base) i 0

theorem clock_poly : Poly (clock p e src scan base) :=
  budget_poly (indexed p e src scan base) (Poly.const 0)

theorem parsed (i : ℕ) (x : X i) :
    let m := printer p e src scan base
    let raw := (m.machine.run i (input i x) (m.time i)).output
    AddressWire.Binary.parse p (n i+need e i) raw = some (code p e src i) := by
  intro m raw
  have out : raw = encode (code p e src i) := (m.generates i x).2
  rw [out,parse_encode]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
