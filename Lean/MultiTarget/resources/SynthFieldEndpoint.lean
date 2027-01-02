import SynthFieldOperand
import StageKeys
import BitRecordMove
import WidePort

/-! Private response operands from reversible Horner evaluations.
The digest, candidate and final addresses are concrete padded bit strings.
The inactive candidate path still performs the same private evaluation.
Only the resulting endpoint is supplied to the register transfer. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n a u t c k m : ℕ}

namespace Response
abbrev Addr (p : Profile) := Bits (bits p)
abbrev Buf (p : Profile) := Bits (p.secBytes*8)

def fetch (f : Fin u → Bits m) (i : Fin u) :=
  Owner.mux f (Owner.hot i) (List.finRange u) (BitRecord.zero _)

theorem fetched (f : Fin u → Bits m) (i : Fin u) : fetch f i = f i := by
  rw [fetch,Owner.mux_eq]
  funext j; simp [QROM.wordXor,BitRecord.zero]

theorem erase (f : Fin u → Bits m) (i : Fin u) :
    Owner.mux f (Owner.hot i) (List.finRange u) (fetch f i) = BitRecord.zero _ := by
  rw [fetched,Owner.mux_eq]
  funext j; simp [QROM.wordXor,BitRecord.zero]

/-- One CNOT from the fallback and two controlled XORs per bit. -/
def choose (c : Bool) (x y : Bits m) : Bits m :=
  fun j => y j ^^ (c && y j) ^^ (c && x j)

theorem choose_eq (c : Bool) (x y : Bits m) : choose c x y = if c then x else y := by
  cases c <;> funext j <;> simp [choose]

theorem field_bits (x : Field p) : List.ofFn (privateCode p x) = Figure5Wire.field x := by
  apply List.ext_getElem (by simp [Nat.mul_comm])
  intro j hj hk
  rw [List.getElem_ofFn,StructPort.Measured.private_bits]
  simp only [List.getElem?_eq_getElem hk,Option.getD_some]

def padded (p : Profile) (l : List Bool) : Addr p :=
  fun j => Figure5LimitedEncoding.pad l j.val

def digestAddress (z : Packet p u c) (i : Fin u) : Addr p :=
  fetch (fun j => privateAddr p (.inl (z.1.keys j))) i

def preAddress (digest : Buf p) (ct : Source.Cipher p) (x : Option (Derive p)) : Addr p :=
  let msg := x.elim ((BitRecord.Reply.bitsOf p).symm (BitRecord.Reply.vacant p)) (fun a => a.2.1)
  padded p (List.ofFn digest ++ Figure5Wire.field msg ++ Figure5Wire.field ct.2)

def finalAddress (ct : Source.Cipher p) (key : Buf p) : Addr p :=
  padded p ((Figure5Profile.wire p).ct ct.1 ++ Figure5Wire.field ct.2 ++ List.ofFn key)

theorem pre_eq (d : Field p) (ct : Source.Cipher p) (x : Option (Derive p)) :
    preAddress (privateCode p d) ct x =
      privateAddr p (.inr (.inl (d,x.elim ((BitRecord.Reply.bitsOf p).symm
        (BitRecord.Reply.vacant p)) (fun a => a.2.1),ct.2))) := by
  rw [preAddress,field_bits]
  rfl

theorem final_eq (ct : Source.Cipher p) (y : Field p) :
    finalAddress ct (privateCode p y) = privateAddr p (.inr (.inr (ct.1,ct.2,y))) := by
  rw [finalAddress,field_bits]
  rfl

variable (z : Packet p u c) (coin : Coins p t) (i : Fin u) (ct : Source.Cipher p)
    (x : Option (Derive p))

def pre : Addr p := preAddress (WidePort.answer coin (digestAddress z i)) ct x

def last : Addr p :=
  let candidate := WidePort.answer coin (pre z coin i ct x)
  let fallback := fetch (fun j => privateCode p (z.1.fallback j)) i
  finalAddress ct (choose x.isSome candidate fallback)

def result : Buf p := WidePort.answer coin (last z coin i ct x)

theorem result_ok [NeZero u] (T : Table p) :
    let V := Stage.context z (PrivateCoins.eval coin) T
    result z coin i ct x = privateCode p (SeedOnly.response V.tables V.pk i ct.1 ct.2 x) := by
  intro V
  rw [result,last,pre,digestAddress,fetched,WidePort.answer_ok,pre_eq,WidePort.answer_ok,
    choose_eq,fetched]
  cases x <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    ite_false,ite_true,final_eq,WidePort.answer_ok] <;> rfl

end Response

def endpoint (z : Packet p u c) (coin : Coins p t) (i : Fin u) (ct : Source.Cipher p)
    (x : Option (Derive p)) : Field p :=
  (BitRecord.Reply.bitsOf p).symm (Response.result z coin i ct x)

theorem endpoint_eq [NeZero u] (z : Packet p u c) (coin : Coins p t) (i : Fin u)
    (ct : Source.Cipher p) (x : Option (Derive p)) (T : Table p) :
    let V := Stage.context z (PrivateCoins.eval coin) T
    endpoint z coin i ct x = SeedOnly.response V.tables V.pk i ct.1 ct.2 x := by
  intro V
  rw [endpoint,Response.result_ok z coin i ct x T]
  exact (BitRecord.Reply.bitsOf p).symm_apply_apply _

namespace Response

/-- Copy a padded address to a clean bus, XOR the private answer and
clear the bus. The measured machine returns its own temporary stack. -/
def call (coin : Coins p t) (x : Addr p) (y : Buf p) :=
  let bus := QROM.wordXor (BitRecord.zero _) x
  let r := WidePort.machine coin bus y
  ((QROM.wordXor bus x,r.1),2*bits p + r.2)

theorem call_ok (coin : Coins p t) (x : Addr p) (y : Buf p) :
    (call coin x y).1 = (BitRecord.zero _,QROM.wordXor y (WidePort.answer coin x),0) ∧
    (call coin x y).2 ≤ 2*bits p+queryWork t (bits p) := by
  have hz : QROM.wordXor (BitRecord.zero _) x = x := by
    funext j; simp [BitRecord.zero,QROM.wordXor]
  have he : QROM.wordXor x x = BitRecord.zero _ := by
    funext j; simp [BitRecord.zero,QROM.wordXor]
  simp only [call,hz,he,(WidePort.measured coin x y).1,(WidePort.measured coin x y).2,
    true_and]
  exact Nat.add_le_add_left (hash_cost p t) _

theorem round_trip (coin : Coins p t) (x : Addr p) :
    (call coin x (BitRecord.zero _)).1 = (BitRecord.zero _,WidePort.answer coin x,0) ∧
    (call coin x (WidePort.answer coin x)).1 = (BitRecord.zero _,BitRecord.zero _,0) := by
  rw [(call_ok ..).1,(call_ok ..).1]
  have hz : QROM.wordXor (BitRecord.zero _) (WidePort.answer coin x) =
      WidePort.answer coin x := by funext j; simp [BitRecord.zero,QROM.wordXor]
  have he : QROM.wordXor (WidePort.answer coin x) (WidePort.answer coin x) =
      BitRecord.zero _ := by funext j; simp [BitRecord.zero,QROM.wordXor]
  rw [hz,he]
  exact ⟨rfl,rfl⟩

variable (z : Packet p u c) (coin : Coins p t) (i : Fin u) (ct : Source.Cipher p)
    (x : Option (Derive p))

def trace : List (Addr p × Buf p) :=
  let d := digestAddress z i
  let a := pre z coin i ct x
  let b := last z coin i ct x
  [(d,BitRecord.zero _),(a,BitRecord.zero _),(b,BitRecord.zero _),
   (b,WidePort.answer coin b),(a,WidePort.answer coin a),(d,WidePort.answer coin d)]

/-- Two user-bank sweeps (load and erase) for both the public-key address
and the fallback. Two three-gate multiplexers per bit for the final key.
The three private reads are reversed in the opposite order. -/
def work :=
  2*(List.finRange u).length*(bits p + p.secBytes*8) + 6*(p.secBytes*8) +
    ((trace z coin i ct x).map (fun o => (call coin o.1 o.2).2)).sum

def limit (users field address t : ℕ) :=
  2*users*(address+field) + 6*field + 6*(2*address+queryWork t address) + Operand.price field + 1

theorem work_bound (n a u' k fee : ℕ) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (b : Field p) :
    work z coin i ct x + blockPhysical fee (Operand.circuit p (bytes _ b) n a u' hk) ≤
      limit u (8*p.secBytes) (bits p) t := by
  have bound (l : List (Addr p × Buf p)) :
      (l.map (fun o => (call coin o.1 o.2).2)).sum ≤
        l.length * (2*bits p + queryWork t (bits p)) := by
    induction l with
    | nil => simp
    | cons o os ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul os.length,
        Nat.add_comm (os.length * _) (2*bits p+queryWork t (bits p))]
      exact Nat.add_le_add (call_ok coin o.1 o.2).2 ih
  have h := bound (trace z coin i ct x)
  rw [show (trace z coin i ct x).length = 6 from rfl] at h
  have t₀ := (Operand.budget p (bytes _ b) n a u' fee hk).2
  have e : 2*u*(bits p + p.secBytes*8) + 6*(p.secBytes*8) =
      2*u*(bits p + 8*p.secBytes) + 6*(8*p.secBytes) := by rw [Nat.mul_comm p.secBytes 8]
  rw [work,limit,List.length_finRange,e]
  omega

theorem transfer [NeZero u] (T : Table p) (r : Header p) (b l : Field p)
    (src : Bits n) (tab : Bits a) (rows : Bits m) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (ψ : State (Register p (width (Operand.prefixSize (8*p.secBytes) n) (8*p.secBytes) a m k))) :
    let V := Stage.context z (PrivateCoins.eval coin) T
    let y := SeedOnly.response V.tables V.pk i ct.1 ct.2 x
    let q := Operand.inputs (Operand.reindex p (result z coin i ct x)) (BitRecord.zero _) src
    gate (PrivateCoins.eval coin) T (block (Operand.circuit p (bytes _ b) n a m hk)) ψ
      (place r q (stamp b l) tab rows k) =
      ψ (place r q (stamp b (Equiv.swap b y l)) tab rows k) := by
  rw [result_ok z coin i ct x T]
  exact Operand.private_run _ _ _ _ _ _ _ _ _ hk ψ

end Response
end
end Frodo.Security.SeedOnly.UniformGate.SynthField
