import PublicGenBinary
import AddressPrintLegacy

/-! Indexed local operations in the binary format of the bitwise machine.
The opcode is still read bit by bit. The three operand readers also supply
the unary length of the old instruction embedded in each record. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open PulseEmit (offsets local_instruction)
open AddressWire (Instr)
open AddressWire.Binary (natBits encode encode_append)
open Demand.Binary (stride encoded_size)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {U C W : ℕ → ℕ} {d w : ℕ}

/-- A legacy operation is delimited separately, even inside a local block. -/
def chunk (xs : List (Token p)) :=
  let bs := Demand.Binary.encode xs
  [true,false] ++ natBits bs.length ++ bs

def legacy (xs : List (Op p (w+1))) := encode (xs.map Instr.legacy)

theorem legacy_nil : legacy (p:=p) (w:=w) [] = [] := rfl

theorem legacy_cons (g : Op p (w+1)) (xs : List (Op p (w+1))) :
    legacy (g :: xs) = chunk (Assembler.instruction g) ++ legacy xs := rfl

theorem legacy_append (xs ys : List (Op p (w+1))) :
    legacy (xs ++ ys) = legacy xs ++ legacy ys := by
  rw [legacy,List.map_append,encode_append]
  rfl

theorem command_length (t : Instruction (Token p)) :
    (Demand.Binary.encode (Binary.command t)).length =
      (t.1 + t.2.1 + t.2.2.1)*stride p + 3*stride p := by
  rw [encoded_size,← Nat.add_mul]
  apply congrArg (· * stride p)
  simp only [Binary.command,offsets,List.length_append,List.length_cons,
    List.length_replicate,List.length_nil]

/-- Print a length by copying one run per cursor step. This avoids a
sum counter and preserves the reader's accesses to all three operands. -/
def runBits {f : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ} (c : Counter (PacketBits p U C) d f) :
    Script (PacketBits p U C) d (fun i z r => List.replicate (f i z r * stride p) true) :=
  (Script.cursor c (List.replicate (stride p) true)).congr (by
    intros
    rw [← copies_single (stride p),← copies_mul,copies_single])

def record {v : SequenceAt (Token p) (fun i => Packet p (U i) (C i))}
    (a : Indexed (PacketBits p U C) d (missing p) v) :
    Script (PacketBits p U C) (d+2) (fun i z r =>
      chunk (Binary.command (a.atPos i z r.tail))) :=
  let moves := ((runBits (a.number .a).weaken).append
    (runBits (a.number .b).weaken)).append (runBits (a.number .c).weaken)
  let length := moves.append (.fixed (natBits (3 * stride p)))
  (((Script.fixed [true,false]).append length).append (Binary.line a)).congr (by
    intro i z r _
    simp only [chunk,command_length,Nat.add_mul,natBits,List.replicate_add,List.append_assoc,
      UniformCircuit.Routine.Streaming.Part.project])

private theorem iterations (xs : List (Local (Header p) (w+1)))
    (f : List ℕ → List Bool) (ctx : List ℕ) (i : ℕ)
    (eq : ∀ j (hj : j < xs.length),
      f ((xs.length-j-1)::(i+j)::ctx) = chunk (Assembler.instruction (Op.localGate xs[j]))) :
    Script.iterations f ctx i xs.length = legacy (xs.map Op.localGate) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head := eq 0 (by simp)
    simp only [List.length_cons,Nat.sub_zero,Nat.add_zero,Nat.add_sub_cancel,
      List.getElem_cons_zero] at head
    have tail (j : ℕ) (hj : j < xs.length) :
        f ((xs.length-j-1)::(i+1+j)::ctx) = chunk (Assembler.instruction (Op.localGate xs[j])) := by
      have e := eq (j+1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right,
        show i+(j+1) = i+1+j by omega] at e
      exact e
    rw [List.length_cons,Script.iterations,head,ih _ tail,List.map_cons,legacy_cons]

def emit {g : PulseEmit.Program p U C W}
    (b : Indexed (PacketBits p U C) d (missing p) (fun i z r => (g i z r).map fields)) :
    Script (PacketBits p U C) d (fun i z r => legacy ((g i z r).map Op.localGate)) :=
  let count := b.count.congr (g:=fun i z r => (g i z r).length) (by intros; rw [List.length_map])
  (Script.forCounter count (record b)).congr (by
    intro i z r _
    apply iterations
    intro j hj
    simp only [Indexed.atPos,List.tail_cons,atReg,List.getElem?_cons_zero,Option.getD_some,
      Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some]
    exact congrArg chunk (local_instruction _))

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
