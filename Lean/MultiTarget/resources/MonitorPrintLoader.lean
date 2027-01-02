import MonitorPrintIndexed
import StreamOfFn

/-! Direct packet-to-gate printer for the detector's digest bank.
Only the slice for the active user is copied into the key request. The
query and reverse tap order are those of the actual placed operations. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint.Digest
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open Physical.Suffix
open UniformCircuit.Routine.Streaming
open AddressWire.Binary (natBits)
open Assembler (literal)
open Demand.Binary (token token_wires encoded_size encode stride keyWidth left right)
open Shadow (fields raw)
open Shadow.Print (moves emitWord fieldWidth tapToken single)
open BitRecord.Reply.Digest (row pick)
open Fetch
open BitSparse.Project (onBank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c w n : ℕ}

def word (p : Profile) (a : ℕ) (op : List Bool) :=
  [true,false] ++ natBits (a * stride p + 3 * stride p) ++
    ((encode (moves p a) ++ op) ++ token (literal (p:=p) .reset))

theorem single_word (a : ℕ) (t : Token p) :
    MonitorPrint.chunk (emitWord a t) = word p a (token t) := by
  have size : (encode (emitWord a t)).length = a * stride p + 3 * stride p := by
    rw [encoded_size,← Nat.add_mul]
    apply congrArg (· * stride p)
    simp [emitWord,moves]
  simp only [MonitorPrint.chunk,word,size]
  simp only [emitWord,Demand.Binary.encode,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

def requestBits (p : Profile) (h : ℕ) (key : List Bool) :=
  let flip := word p h (token (literal (p:=p) .flip))
  flip ++ word p h key ++ flip

def sampleBits (p : Profile) (a i : ℕ) (js : List (Fin (fieldWidth p))) :=
  js.flatMap fun j => word p (a + (j.val + fieldWidth p*i)) (token (tapToken p j))

def keyBits (z : Packet p u c) (i : ℕ) :=
  left p ++ ((serial true z).drop (i*keyWidth p)).take (keyWidth p) ++ right p

def hashBits (p : Profile) := MonitorPrint.chunk [literal (p:=p) .hash,literal .reset]

def rowBits (z : Packet p u c) (a i : ℕ) :=
  let h := requestBits p (a+fieldWidth p*u) (keyBits z i)
  h ++ hashBits p ++ sampleBits p a i (List.finRange _).reverse ++ hashBits p ++ h

theorem shifted {a b : ℕ} (xs ys : Ops p b) :
    legacy (onBank a (xs++ys)) = legacy (onBank a xs) ++ legacy (onBank a ys) := by
  rw [onBank,Placement.lift,List.map_append,legacy_append]
  rfl

theorem request_eq (v : Pub p) (a : ℕ) (i : Fin (w+1)) :
    legacy (onBank (w:=w) a (ask (request (p:=p) (.inr (.inl v))) i)) =
      requestBits p (a+i.val) (token (Demand.keyToken v)) := by
  simp only [requestBits,onBank,Placement.lift,ask,List.map_cons,List.map_nil,
    Placement.op,Placement.wire,legacy_cons,legacy_nil,List.append_nil,Assembler.instruction,single,single_word,
    List.append_assoc]
  rfl

theorem samples_eq (keys : Fin u → Pub p) (a w : ℕ) (i : Fin u) :
    legacy (onBank (w:=fields p u+w) a (samples (pick keys) w
      (BitRecord.Reply.Digest.Rows.slice p i))) =
      sampleBits p a i.val (List.finRange _).reverse := by
  rw [samples,BitRecord.Reply.Digest.Rows.slice,← List.map_reverse]
  generalize (List.finRange _).reverse = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.flatMap_cons,shifted,ih,sampleBits,sampleBits,List.flatMap_cons]
    simp only [sampleBit,pick,Equiv.symm_apply_apply,lane,capture,onBank,Placement.lift,
      List.map_cons,List.map_nil,Placement.op,legacy_cons,legacy_nil,List.append_nil,Assembler.instruction,single,
      single_word]
    rfl

private theorem hash_eq (p : Profile) (a w : ℕ) :
    legacy (onBank (p:=p) (w:=w) a [.privateHash]) = hashBits p := by
  change hashBits p ++ [] = hashBits p
  rw [List.append_nil]

theorem row_eq (z : Packet p u c) (a w : ℕ) (i : Fin u) :
    legacy (onBank (w:=fields p u+w) a (BitRecord.Reply.Digest.Rows.chunk z.1.keys w i)) = rowBits z a i.val := by
  unfold BitRecord.Reply.Digest.Rows.chunk batchAt
  dsimp only
  rw [shifted,shifted,shifted,shifted,samples_eq]
  unfold row
  rw [request_eq]
  erw [hash_eq p a (fields p u+w)]
  simp only [rowBits,keyBits,Shadow.Print.slice,token_wires,Fin.val_natAdd,Fin.val_zero,
    Nat.add_zero,fields,fieldWidth,Nat.mul_comm u]

theorem bank_eq (z : Packet p u c) (a w : ℕ) :
    legacy (onBank (w:=fields p u+w) a (BitRecord.Reply.Digest.Rows.code z.1.keys w)) =
    (List.finRange u).flatMap fun i => rowBits z a i.val := by
  unfold BitRecord.Reply.Digest.Rows.code
  generalize List.finRange u = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,List.flatMap_cons,shifted,ih,row_eq]

open private Binary.moves from PublicGenBinary
variable {U C : ℕ → ℕ} {d : ℕ}
local notation "In" => PacketBits p U C

def printWord {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
    {b : ∀ i, Packet p (U i) (C i) → List ℕ → List Bool}
    (a : Counter In d v) (op : Script In d b) :
    Script In d (fun i z r => word p (v i z r) (b i z r)) :=
  let start := (Script.fixed [true,false]).append (AddressWire.Print.unary p a)
  let addr := (Script.fixed (token (literal (p:=p) .reset))).append (Binary.moves a (literal .incA))
  start.append ((addr.append op).append (.fixed (token (literal (p:=p) .reset))))

variable (x : Input) {A : ℕ → ℕ}
    (base : Counter (PacketBits x.p x.u x.c) (d+2) (fun i _ _ => A i))

def printRequest :
    Script (PacketBits x.p x.u x.c) (d+2) (fun i z r =>
      requestBits x.p (A i + fieldWidth x.p * x.u i) (keyBits z (atReg 1 r))) :=
  let h := base.add (Counter.unary x.users (fieldWidth x.p))
  let flip := printWord h (.fixed (token (literal (p:=x.p) .flip)))
  let key := ((Script.fixed (left x.p)).append
    (Shadow.Print.keyRead (U:=x.u) (C:=x.c) (d:=d) x.p)).append (.fixed (right x.p))
  (flip.append (printWord h key)).append flip

def printSamples : (js : List (Fin (fieldWidth x.p))) →
    Script (PacketBits x.p x.u x.c) (d+2) (fun i _ r =>
      sampleBits x.p (A i) (atReg 1 r) js)
  | [] => .fixed []
  | j :: js =>
    let pos := Counter.reg (input:=PacketBits x.p x.u x.c) (d:=d+2) ⟨1,by omega⟩
    let offset := (Counter.const j.val).add ((Counter.const (fieldWidth x.p)).mul pos)
    let h := base.add offset
    (printWord h (.fixed (token (tapToken x.p j)))).append (printSamples js)

def printRow : Script (PacketBits x.p x.u x.c) (d+2)
    (fun i z r => rowBits z (A i) (atReg 1 r)) :=
  let req := printRequest x base
  let samples := printSamples x base (List.finRange _).reverse
  (((req.append (.fixed (hashBits x.p))).append samples).append (.fixed (hashBits x.p))).append req

def load (d : ℕ) :
    Script (PacketBits x.p x.u x.c) d (fun i z _ => legacy (Loader.ops x i z)) :=
  (Script.forSize x.users (printRow x (Address.number x (d+2) Address.first))).congr (by
    intro i z r _
    rw [Script.iterations_ofFn _ _ _ _ (rowBits z (Address.first.eval x i)) (by intros;rfl),
      Loader.ops,WideRead.Board.loader,bank_eq,Address.first_eq,
      List.flatMap_def,List.finRange,List.map_ofFn]
    simp only [Nat.zero_add]
    rfl)

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint.Digest
