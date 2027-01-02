import AddressPrint
import AddressBridgeRoute
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (line encode natBits pinBits encode_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n d : ℕ} {W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v : ∀ i, X i → List ℕ → ℕ}

/-! One reply exchange uses two DRIVE instructions and one TAP.
The work index occurs once in the unary record length and once
as a run of cursor-advance tokens. Both copies use the same counter. -/
open MatrixOracle.Demand.Binary (token token_size encoded_size stride)
open Assembler (literal)
open AddressWire.Binary (old)

def reply (drive : Bool) (j : ReplyPin p) {w : ℕ} (i : Fin (w+1)) : Op p (w+1) :=
  if drive then .drive none j i else .tap j i

def opToken (drive : Bool) (j : ReplyPin p) : Token p :=
  (if drive then Tag.poke else Tag.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)

def advance (p : Profile) := token (literal (p:=p) .incA)
def reset (p : Profile) := token (literal (p:=p) .reset)
def suffix (drive : Bool) (j : ReplyPin p) :=
  MatrixOracle.Demand.Binary.encode [opToken drive j,literal .reset]

private theorem rep (l : List Bool) (m : ℕ) :
    Gen.copies m l = (List.replicate m l).flatten := rfl

private theorem repeat_token (t : Token p) (m : ℕ) :
    MatrixOracle.Demand.Binary.encode (List.replicate m t) = Gen.copies m (token t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,MatrixOracle.Demand.Binary.encode,List.flatMap_cons,
      ← MatrixOracle.Demand.Binary.encode,ih,rep _ (m+1),List.replicate_succ,List.flatten_cons]
    rfl

def content (drive : Bool) (j : ReplyPin p) (i : ℕ) :=
  reset p ++ Gen.copies i (advance p) ++ suffix drive j

theorem old_form (drive : Bool) (j : ReplyPin p) {w : ℕ} (i : Fin (w+1)) :
    old (reply drive j i) = content drive j i.val := by
  have e : Assembler.instruction (reply drive j i) =
      (literal .reset :: List.replicate i.val (literal .incA)) ++
        [opToken drive j,literal .reset] := by
    cases drive <;> simp [reply,Assembler.instruction,Assembler.issue,Assembler.move,opToken]
  rw [old,e,content,advance,← repeat_token,suffix,reset]
  simp only [MatrixOracle.Demand.Binary.encode,List.flatMap_append,List.flatMap_cons,
    List.append_assoc]

theorem copies_length (l : List Bool) (m : ℕ) : (Gen.copies m l).length = m*l.length := by
  induction m with
  | zero => simp [Gen.copies]
  | succ m ih =>
    rw [rep _ (m+1),List.replicate_succ,List.flatten_cons,List.length_append,← rep,ih,
      Nat.succ_mul,Nat.add_comm]

theorem old_length (drive : Bool) (j : ReplyPin p) {w : ℕ} (i : Fin (w+1)) :
    (old (reply drive j i)).length = i.val * stride p + 3*stride p := by
  rw [old_form,content,List.length_append,List.length_append,copies_length,suffix,reset,advance,
    token_size,token_size,encoded_size]
  simp only [stride,List.length_cons,List.length_nil]
  omega

def body (drive : Bool) (j : ReplyPin p) (c : Counter input d v) :
    Script input d (fun i x r => content drive j (v i x r)) :=
  ((Script.fixed (reset p)).append (Script.cursor c (advance p))).append (.fixed (suffix drive j))

def unary (p : Profile) (c : Counter input d v) :
    Script input d (fun i x r => natBits (v i x r * stride p + 3*stride p)) :=
  ((Script.cursor c (List.replicate (stride p) true)).append (.fixed (natBits (3*stride p)))).congr
    (by
      intro i x r _
      rw [natBits,natBits,List.replicate_add,← copies_single (stride p),← copies_mul,
        copies_single,List.append_assoc])

def replyPrint (drive : Bool) (j : ReplyPin p)
    {pos : ∀ i, X i → List ℕ → Fin (W i+1)}
    (c : Counter input d (fun i x r => (pos i x r).val)) :
    Script input d (fun i x r => line (Instr.legacy (reply drive j (pos i x r)))) :=
  (((Script.fixed [true,false]).append (unary p c)).append (body drive j c)).congr
    (by intro i x r _;rw [line,old_length,old_form])

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
