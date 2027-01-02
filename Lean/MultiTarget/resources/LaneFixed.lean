import MonitorPrintIndexed
import RouteEmbed

/-! Print an arbitrary fixed register program at variable wire numbers.
    Only the correspondence proof requires the addresses to be an injection.
    Thus a printer for a public case may be built before testing that case. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Fixed
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Assembler (literal)
open PublicGen.MonitorPrint (chunk legacy command_length)
open PublicGen.Binary (command)
open MatrixOracle.Demand.Binary (token)
open Routed.PulseEmit (offsets)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {n w d : ℕ}

def record (a b c : ℕ) (t : Token p) := chunk (command (a,b,c,t))

def line (f : Fin n → ℕ) : Op p n → List Bool
  | .localGate (.x i) => record (f i) 0 0 (literal (p:=p) .flip)
  | .localGate (.cx i j) => record (f i) (f j) 0 (literal (p:=p) .cx)
  | .localGate (.ccx i j k) => record (f i) (f j) (f k) (literal (p:=p) .ccx)
  | .localGate (.had i) => record (f i) 0 0 (literal (p:=p) .had)
  | .localGate (.t i) => record (f i) 0 0 (literal (p:=p) .t)
  | .localGate (.tdg i) => record (f i) 0 0 (literal (p:=p) .tdg)
  | .localGate (.read v i) => record (f i) 0 0 (.read,v,(initial p 0).1)
  | .localGate (.swap u v i) => record (f i) 0 0 (.swap,u,v)
  | .tap j i => record (f i) 0 0 (.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive none j i => record (f i) 0 0 (.poke,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive (some k) j i => record (f i) 0 0
      (.shear,ReplyPin.mask (initial p 0).1 k,ReplyPin.mask (initial p 0).1 j)
  | .shared => chunk (p:=p) [literal .expand,literal .reset]
  | .privateHash => chunk (p:=p) [literal .hash,literal .reset]

def encode (f : Fin n → ℕ) (ops : List (Op p n)) := ops.flatMap (line f)

theorem line_correct (f : Fin n → ℕ) (op : Op p n)
    (e : Fin n ↪ Fin (w+1)) (ok : ∀ i, f i = (e i).val) :
    line f op = AddressWire.Binary.line (.legacy (UniformGate.Placement.op e op)) := by
  have equal : f = fun i => (e i).val := funext ok
  subst f
  cases op with
  | localGate g => cases g <;> rfl
  | drive s j i => cases s <;> rfl
  | _ => rfl

theorem correct (f : Fin n → ℕ) (ops : List (Op p n))
    (e : Fin n ↪ Fin (w+1)) (ok : ∀ i, f i = (e i).val) :
    encode f ops = AddressWire.Binary.encode
      ((UniformGate.Placement.lift e ops).map AddressWire.Instr.legacy) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [encode,List.flatMap_cons,UniformGate.Placement.lift,List.map_cons,
      AddressWire.Binary.encode,line_correct f op e ok] at ih ⊢
    rw [ih]

private def advance {f : ∀ i, X i → List ℕ → ℕ} (c : Counter input d f) (t : Token p) :
    Script input d (fun i x r => MatrixOracle.Demand.Binary.encode (List.replicate (f i x r) t)) :=
  (Script.cursor c (token t)).congr (by
    intros
    rw [MatrixOracle.Demand.Binary.encode,List.flatMap_def,List.map_replicate]
    rfl)

private def printRecord {a b c : ∀ i, X i → List ℕ → ℕ}
    (A : Counter input d a) (B : Counter input d b) (C : Counter input d c) (t : Token p) :
    Script input d (fun i x r => record (a i x r) (b i x r) (c i x r) t) :=
  let reset := Script.fixed (input:=input) (d:=d) (token (literal (p:=p) .reset))
  let addr := ((advance A (literal (p:=p) .incA)).append
    (advance B (literal (p:=p) .incB))).append (advance C (literal (p:=p) .incC))
  let content := (reset.append addr).append ((Script.fixed (token t)).append reset)
  let header := (Script.fixed [true,false]).append (AddressWire.Print.unary p ((A.add B).add C))
  (header.append content).congr (by
    intro i x r _
    rw [record,chunk,command_length]
    simp only [command,offsets,MatrixOracle.Demand.Binary.encode,List.cons_append,
      List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc])


variable (f : ∀ i, X i → List ℕ → Fin n → ℕ)
    (wire : ∀ j, Counter input d (fun i x r => f i x r j))

private def printLine : (op : Op p n) → Script input d (fun i x r => line (f i x r) op)
  | .localGate (.x i) => printRecord (wire i) (.const 0) (.const 0) (literal (p:=p) .flip)
  | .localGate (.cx i j) => printRecord (wire i) (wire j) (.const 0) (literal (p:=p) .cx)
  | .localGate (.ccx i j k) => printRecord (wire i) (wire j) (wire k) (literal (p:=p) .ccx)
  | .localGate (.had i) => printRecord (wire i) (.const 0) (.const 0) (literal (p:=p) .had)
  | .localGate (.t i) => printRecord (wire i) (.const 0) (.const 0) (literal (p:=p) .t)
  | .localGate (.tdg i) => printRecord (wire i) (.const 0) (.const 0) (literal (p:=p) .tdg)
  | .localGate (.read v i) => printRecord (wire i) (.const 0) (.const 0) (.read,v,(initial p 0).1)
  | .localGate (.swap u v i) => printRecord (wire i) (.const 0) (.const 0) (.swap,u,v)
  | .tap j i => printRecord (wire i) (.const 0) (.const 0)
      (.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive none j i => printRecord (wire i) (.const 0) (.const 0)
      (.poke,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive (some k) j i => printRecord (wire i) (.const 0) (.const 0)
      (.shear,ReplyPin.mask (initial p 0).1 k,ReplyPin.mask (initial p 0).1 j)
  | .shared => .fixed (chunk (p:=p) [literal .expand,literal .reset])
  | .privateHash => .fixed (chunk (p:=p) [literal .hash,literal .reset])

def script : (ops : List (Op p n)) → Script input d (fun i x r => encode (f i x r) ops)
  | [] => .fixed []
  | op :: tail => (printLine f wire op).append (script tail)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Fixed
