import MonitorPrintCost

/-! Emit the actual binary address-wire records for an indexed list of
local gates. The input alphabet and register context need not come from
a particular packet layout. Each opcode is requested one bit at a time. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (fields missing)
open PublicGen.MonitorPrint (chunk legacy command_length)
open PublicGen.Binary (command)
open Assembler (literal)
open Routed.PulseEmit (offsets local_instruction)
open MatrixOracle.Demand.Binary (token encode stride)
open AddressWire.Print (meter loopFee loop_poly)
open private PublicGen.Binary.atBit PublicGen.Binary.collect from PublicGenBinary
open private PublicGen.MonitorPrint.iterations from MonitorPrintIndexed
open private PublicGen.MonitorPrint.loop_bound from MonitorPrintCost
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {d : ℕ} {v : SequenceAt (Token p) X} (a : Indexed input d (missing p) v)

private def bit (j : ℕ) : Script input (d+2) (fun i x r =>
    [PublicGen.Binary.atBit j (a.atPos i x r.tail).2.2.2]) :=
  let c := (a.number (.tag fun t => (PublicGen.Binary.atBit j t).toNat)).weaken
  ((Read.lt (Counter.const 0) c).branch (body:=fun b _ _ _ => [b])
    (fun _ => Script.fixed _)).congr (by
    intro i x r _
    change [decide (0 < (PublicGen.Binary.atBit j (a.atPos i x r.tail).2.2.2).toNat)] = _
    cases PublicGen.Binary.atBit j (a.atPos i x r.tail).2.2.2 <;> rfl)

private def bits : (js : List ℕ) → Script input (d+2) (fun i x r =>
    js.map fun j => PublicGen.Binary.atBit j (a.atPos i x r.tail).2.2.2)
  | [] => .fixed []
  | j :: js => (bit a j).append (bits js)

private def advance {f : ∀ i, X i → List ℕ → ℕ} (c : Counter input d f) (t : Token p) :
    Script input d (fun i x r => encode (List.replicate (f i x r) t)) :=
  (Script.cursor c (token t)).congr (by
    intros
    rw [encode,List.flatMap_def,List.map_replicate]
    rfl)

private def line : Script input (d+2) (fun i x r => encode (command (a.atPos i x r.tail))) :=
  let reset := Script.fixed (input:=input) (d:=d+2) (token (literal (p:=p) .reset))
  let moves := ((advance (a.number .a).weaken (literal .incA)).append
    (advance (a.number .b).weaken (literal .incB))).append (advance (a.number .c).weaken (literal .incC))
  let op : Script input (d+2) (fun i x r => token (a.atPos i x r.tail).2.2.2) :=
    (bits a (List.range (23+2*portWidth p))).congr (fun _ _ _ _ => PublicGen.Binary.collect _)
  ((reset.append moves).append (op.append reset)).congr (by
    intro i x r _
    simp only [command,offsets,encode,List.cons_append,List.flatMap_cons,List.flatMap_append,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl)

def record : Script input (d+2) (fun i x r => chunk (command (a.atPos i x r.tail))) :=
  let size := (((a.number .a).add (a.number .b)).add (a.number .c)).weaken
  (((Script.fixed [true,false]).append (AddressWire.Print.unary p size)).append (line a)).congr (by
    intro i x r _
    rw [chunk,command_length]
    rfl)

/-- Print the sequence using an outer count and two register positions. -/
def emit {w : ℕ → ℕ} {g : ∀ i, List (Local (Header p) (w i+1))}
    (b : Indexed input d (missing p) (fun i _ _ => (g i).map fields)) :
    Script input d (fun i _ _ => legacy ((g i).map Op.localGate)) :=
  let count := b.count.congr (g:=fun i _ _ => (g i).length) (by intros; rw [List.length_map])
  (Script.forCounter count (record b)).congr (by
    intro i x r _
    apply PublicGen.MonitorPrint.iterations
    intro j hj
    simp only [Indexed.atPos,List.tail_cons,atReg,List.getElem?_cons_zero,Option.getD_some,
      Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some]
    exact congrArg chunk (local_instruction _))

def budget (i R : ℕ) :=
  let k := a.count.time i R
  loopFee (a.count.program (α:=Bool)).states k R (meter (record a) i (Script.loopSize k R))

theorem emit_bound {w : ℕ → ℕ} {g : ∀ i, List (Local (Header p) (w i+1))}
    (b : Indexed input d (missing p) (fun i _ _ => (g i).map fields)) (i R : ℕ) :
    meter (emit (g:=g) b) i R ≤ budget b i R := by
  rw [emit,AddressWire.Print.meter_congr]
  exact PublicGen.MonitorPrint.loop_bound _ _ _ _ _ _ le_rfl

theorem budget_poly {R : ℕ → ℕ} (h : Poly R) :
    Poly fun i => budget a i (R i) := by
  have k := a.count.poly h
  have r := (((Poly.const 2).mul k).add (Poly.const 2)).add h
  exact loop_poly (Poly.const _) k h
    ((Poly.const (record a).states).add ((record a).poly r))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkPrint
