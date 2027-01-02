import WidePrintKey

/-! Shape of the actual shifted digest bank. The operational addresses
are derived from the placement, including the reversed tap order.
No assumption about the public keys being distinct is used. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
abbrev fieldWidth (p : Profile) := p.secBytes*8
open BitRecord.Reply.Digest (row pick)
open BitRecord.Reply.Digest.Rows (slice chunk)
open Fetch
open BitSparse.Project (onBank shift)

def moves (p : Profile) (offset : ℕ) := [literal (p:=p) .reset] ++ List.replicate offset (literal .incA)

def emitWord (offset : ℕ) (t : Token p) := moves p offset ++ [t] ++ [literal .reset]

def tapToken (p : Profile) (j : Fin (fieldWidth p)) : Token p :=
  (.tap,ReplyPin.mask (initial p 0).1 (.inr j),(initial p 0).1)

def taps (p : Profile) (a i : ℕ) (js : List (Fin (fieldWidth p))) :=
  js.flatMap fun j => emitWord (a + (j.val + fieldWidth p*i)) (tapToken p j)

def requestWord (h : ℕ) (key : Pub p) :=
  emitWord h (literal (p:=p) .flip) ++ emitWord h (Demand.keyToken key) ++
    emitWord h (literal .flip)

def digestWord (z : Packet p u c) (a i : ℕ) :=
  let h := requestWord (a + fieldWidth p*u) (publicKey z i)
  let q := [literal (p:=p) .hash,literal .reset]
  h ++ q ++ taps p a i (List.finRange _).reverse ++ q ++ h

theorem single (i : Fin (n+1)) (t : Token p) :
    Assembler.issue i 0 0 t = emitWord i.val t := by
  simp [Assembler.issue,Assembler.move,emitWord,moves]

theorem ins_append (xs ys : Ops p w) : ins (xs ++ ys) = ins xs ++ ins ys := List.flatMap_append

theorem shifted {a b : ℕ} (xs ys : Ops p b) :
    ins (onBank a (xs++ys)) = ins (onBank a xs) ++ ins (onBank a ys) := by
  rw [onBank,Placement.lift,List.map_append,ins_append]
  rfl

theorem request_eq (v : Pub p) (a : ℕ) (i : Fin (w+1)) :
    ins (onBank (w:=w) a (ask (request (p:=p) (.inr (.inl v))) i)) =
      requestWord (a+i.val) v := by
  simp only [requestWord,onBank,Placement.lift,ask,List.map_cons,List.map_nil,
    Placement.op,Placement.wire,ins,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Assembler.instruction,single,List.append_assoc]
  rfl

theorem samples_eq (keys : Fin u → Pub p) (a w : ℕ) (i : Fin u) :
    ins (onBank (w:=fields p u+w) a (samples (pick keys) w
      (BitRecord.Reply.Digest.Rows.slice p i))) =
      taps p a i.val (List.finRange _).reverse := by
  rw [samples,BitRecord.Reply.Digest.Rows.slice,← List.map_reverse]
  generalize (List.finRange _).reverse = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.flatMap_cons,shifted,ih,taps,taps,List.flatMap_cons]
    simp only [sampleBit,pick,Equiv.symm_apply_apply,lane,capture,onBank,Placement.lift,List.map_cons,
      List.map_nil,Placement.op,ins,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Assembler.instruction,single]
    rfl

theorem digest_eq (z : Packet p u c) (a w : ℕ) (i : Fin u) :
    ins (onBank (w:=fields p u+w) a (chunk z.1.keys w i)) = digestWord z a i.val := by
  unfold chunk batchAt
  dsimp only
  rw [shifted,shifted,shifted,shifted,samples_eq]
  unfold row
  rw [request_eq]
  simp only [digestWord,publicKey,dite_eq_left i.isLt,Fin.eta,Fin.val_natAdd,Fin.val_zero,
    Nat.add_zero,fields,fieldWidth,Nat.mul_comm u]
  rfl

theorem bank_eq (z : Packet p u c) (a w : ℕ) :
    ins (onBank (w:=fields p u+w) a (BitRecord.Reply.Digest.Rows.code z.1.keys w)) =
    (List.finRange u).flatMap fun i => digestWord z a i.val := by
  unfold BitRecord.Reply.Digest.Rows.code
  generalize List.finRange u = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,List.flatMap_cons,shifted,ih,digest_eq]

theorem pre_words (z : Packet p u c) (w : ℕ) :
    ins (pre z w) = (List.finRange u).flatMap fun i => digestWord z (raw p w) i.val :=
  bank_eq z _ _

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
