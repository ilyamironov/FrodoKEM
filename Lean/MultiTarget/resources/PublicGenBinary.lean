import PublicGenIndex
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Print a local gate stream from an indexed reader. Request one bit
of a literal at a time, so that decoding a token does not require a
case split over every possible pair of header contents. -/
namespace Binary
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open Assembler (literal ins instruction)
open Demand.Binary (encode token token_size)
open PulseEmit (offsets local_instruction)
variable {p : Profile} {U C W : ℕ → ℕ} {d : ℕ}

private def atBit (j : ℕ) (t : Token p) := ((token t)[j]?).getD false

private theorem collect (t : Token p) :
    (List.range (23+2*portWidth p)).map (fun j => atBit j t) = token t := by
  apply List.ext_getElem
  · simp [token_size]
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,atBit,List.getElem?_eq_getElem hj]
  rfl

variable {v : SequenceAt (Token p) (fun i => Packet p (U i) (C i))}
    (a : Indexed (PacketBits p U C) d (missing p) v)

private def one (j : ℕ) : Script (PacketBits p U C) (d+2) (fun n z r =>
    [atBit j (a.atPos n z r.tail).2.2.2]) :=
  let c := (a.number (.tag fun t => (atBit j t).toNat)).weaken
  ((Read.lt (Counter.const 0) c).branch (body:=fun b _ _ _ => [b])
    (fun _ => Script.fixed _)).congr (by
    intro i z r _
    change [decide (0 < (atBit j (a.atPos i z r.tail).2.2.2).toNat)] = [atBit j (a.atPos i z r.tail).2.2.2]
    cases atBit j (a.atPos i z r.tail).2.2.2 <;> rfl)

private def literalBits : (js : List ℕ) → Script (PacketBits p U C) (d+2) (fun i z r =>
    js.map fun j => atBit j (a.atPos i z r.tail).2.2.2)
  | [] => .fixed []
  | j :: js => (one a j).append (literalBits js)

private def opcode : Script (PacketBits p U C) (d+2) (fun i z r =>
    token (a.atPos i z r.tail).2.2.2) :=
  (literalBits a (List.range (23+2*portWidth p))).congr (fun _ _ _ _ => collect _)

private def moves {f : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
    (c : Counter (PacketBits p U C) d f) (t : Token p) :
    Script (PacketBits p U C) d (fun n z r => encode (List.replicate (f n z r) t)) :=
  (Script.cursor c (token t)).congr (by
    intro i z r _
    unfold UniformCircuit.Routine.Gen.copies encode
    induction f i z r with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,
        List.flatMap_cons,ih])

def command (t : Instruction (Token p)) :=
  offsets p t.1 t.2.1 t.2.2.1 ++ [t.2.2.2,literal .reset]

def line : Script (PacketBits p U C) (d+2) (fun i z r => encode (command (a.atPos i z r.tail))) :=
  let reset := Script.fixed (input:=(PacketBits p U C)) (d:=d+2) (token (literal (p:=p) .reset))
  let addr := ((moves (a.number .a).weaken (literal .incA)).append
    (moves (a.number .b).weaken (literal .incB))).append (moves (a.number .c).weaken (literal .incC))
  ((reset.append addr).append ((opcode a).append reset)).congr (by
    intro i z r _
    simp only [command,offsets,encode,List.cons_append,List.flatMap_cons,List.flatMap_append,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl)

private theorem iterations (f : List ℕ → List (Token p)) (r : List ℕ) (j k : ℕ) :
    Script.iterations (fun ctx => encode (f ctx)) r j k =
      encode (Script.iterations f r j k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Script.iterations,Script.iterations,ih]; simp only [encode,List.flatMap_append]

def emit {g : PulseEmit.Program p U C W}
    (b : Indexed (PacketBits p U C) d (missing p) (fun i z r => (g i z r).map fields))
    : Script (PacketBits p U C) d (fun i z r => encode (ins ((g i z r).map Op.localGate))) :=
  let count := b.count.congr (g:=fun i z r => (g i z r).length) (by intros; rw [List.length_map])
  (Script.forCounter count (line b)).congr (by
    intro i z r _
    rw [iterations]
    apply congrArg encode
    apply PulseEmit.iterations_ins
    intro j hj
    simp only [Indexed.atPos,List.tail_cons,atReg,List.getElem?_cons_zero,Option.getD_some,
      Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some]
    exact local_instruction _)

private theorem append (x y : List (Token p)) : encode (x ++ y) = encode x ++ encode y :=
  List.flatMap_append

private theorem framed {w : ℕ} (xs : List (Op p (w+1))) :
    encode (p:=p) [literal .boot] ++ encode (ins xs) ++
      encode (p:=p) [literal .reset,literal .tail,literal .reset] = SynthReader.bits xs := by
  rw [← append,← append]
  change _ = encode (Placement.tokens xs)
  apply congrArg encode
  simp [Placement.tokens,Placement.listing,Assembler.emit,Assembler.segments,Assembler.move]
  rfl

def stream (g : PulseEmit.Program p U C W)
    (b : Indexed (PacketBits p U C) 0 (missing p) (fun i z r => (g i z r).map fields)) :
    Script (PacketBits p U C) 0 (fun i z r => SynthReader.bits ((g i z r).map Op.localGate)) :=
  let start := Script.fixed (input:=(PacketBits p U C)) (d:=0) (encode (p:=p) [literal .boot])
  let stop := Script.fixed (input:=(PacketBits p U C)) (d:=0) (encode (p:=p)
    [literal .reset,literal .tail,literal .reset])
  ((start.append (emit (g:=g) b)).append stop).congr (fun i z r _ =>
    framed ((g i z r).map Op.localGate))

end Binary
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
