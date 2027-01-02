import MarkVerified
import SynthFieldOperand

/-! Wire projections used by the slot marker. The only branches in an
octet selection are on static indices. Message chunks and noise words
use the same low-bit-first order as the byte decoder. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Source.Adaptive.Readout Physical.Suffix
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private StructPort.Measured.bit_at from RouteReadBits
variable {p : Profile} {I : Type} {n m : ℕ}

def byteIndex (a : Fin n) (b : Fin 8) : Fin (8*n) :=
  ⟨b.val + 8*a.val, by omega⟩

theorem byteIndex_eval (x : Ietf.Bytes n) (a : Fin n) (b : Fin 8) :
    bytes n x (byteIndex a b) = (x.get a).toBitVec.getLsbD b := by
  have hb := StructPort.Measured.bit_at (Ietf.octets x) a.val (by simp [Ietf.octets]) b
  rw [List.getElem?_eq_getElem (by rw [show Figure5Wire.bits (Ietf.octets x) =
      Figure5Wire.field x from rfl,Figure5Wire.field_length]; omega)] at hb
  exact Option.some.inj hb

def octet (f : Fin (8*n) → Expr I) (a : ℕ) (b : Fin 8) : Expr I :=
  if h : a < n then f (byteIndex ⟨a,h⟩ b) else .bit false

theorem octet_eval {f : Fin (8*n) → Expr I} {y : I → Bool} {x : Ietf.Bytes n}
    (h : ∀ j, (f j).eval y = bytes n x j) (a : ℕ) (b : Fin 8) :
    (octet f a b).eval y = (Ietf.byteAt x a).toBitVec.getLsbD b := by
  unfold octet Ietf.byteAt
  by_cases ok : a < n
  · rw [dite_eq_left ok,dite_eq_left ok,h,byteIndex_eval]
    rfl
  · rw [dite_eq_right ok,dite_eq_right ok]
    exact (BitVec.getLsbD_zero (w:=8) (i:=b.val)).symm

def leWord (f : Fin (8*n) → Expr I) (a : ℕ) (b : Fin 16) : Expr I :=
  if h : b.val < 8 then octet f (2*a) ⟨b,h⟩
    else octet f (2*a+1) ⟨b.val-8, by omega⟩

theorem leWord_eval {f : Fin (8*n) → Expr I} {y : I → Bool} {x : Ietf.Bytes n}
    (h : ∀ j, (f j).eval y = bytes n x j) (a : ℕ) (b : Fin 16) :
    (leWord f a b).eval y = (BitVec.ofNat 16 (Ietf.read16 x a)).getLsbD b := by
  rw [←Arithmetic.SampleCells.little_eq,Arithmetic.SampleCells.little,BitVec.getLsbD_append,leWord]
  by_cases ok : b.val < 8
  · rw [dite_eq_left ok, ite_eq_left ok, octet_eval h]
  · rw [dite_eq_right ok, ite_eq_right ok, octet_eval h]

def msgChunk (p : Profile) (f : Fin (8*p.secBytes) → Expr I)
    (i j : Fin 8) (k : Fin p.b) : Expr I :=
  let n := p.b*(Ietf.cellIndex i j).val+k.val
  octet f (n/8) ⟨n%8,Nat.mod_lt _ (by decide)⟩

theorem msgChunk_eval {f : Fin (8*p.secBytes) → Expr I} {y : I → Bool} {x : Field p}
    (h : ∀ b, (f b).eval y = bytes _ x b) (i j : Fin 8) (k : Fin p.b) :
    (msgChunk p f i j k).eval y = (Ietf.messageChunk p x (Ietf.cellIndex i j)).getLsbD k := by
  rw [←Arithmetic.SampleCells.wireChunk_eq _ _ _ _ k.isLt]
  unfold msgChunk Arithmetic.SampleCells.wireChunk
  exact octet_eval h _ _

theorem decode_low (x : Bits (n+m)) (i : Fin n) :
    ((@concat n m).symm x).1 i = x (Fin.castAdd m i) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (@concat n m).surjective x
  rw [Equiv.symm_apply_apply,low]

theorem decode_high (x : Bits (n+m)) (i : Fin m) :
    ((@concat n m).symm x).2 i = x (Fin.natAdd n i) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (@concat n m).surjective x
  rw [Equiv.symm_apply_apply,high]

open AdaptiveNoise

def noiseIndex (p : Profile) (i : Fin (8*(2*Fintype.card (AdaptiveNoise.slots p.n .enc)))) :
    Fin (rowBits p) :=
  Fin.natAdd 1 (Fin.natAdd (8*(2*Fintype.card (AdaptiveNoise.slots p.n .key))) i)

theorem noiseIndex_eval (ans : Bits (rowBits p)) (i : Fin (8*(2*Fintype.card (AdaptiveNoise.slots p.n .enc)))) :
    ans (noiseIndex p i) = bytes _ (Arithmetic.response p ans) i := by
  rw [Arithmetic.response,SynthScan.bytes_unpack,decode_high,decode_high]
  rfl

theorem bank_eval (b : BitRecord.Reply.Buf p) :
    SynthField.Operand.reindex p b = bytes _ ((BitRecord.Reply.bitsOf p).symm b) := by
  have h := SynthField.Operand.private_bytes (p:=p) ((BitRecord.Reply.bitsOf p).symm b)
  change SynthField.Operand.reindex p (BitRecord.Reply.bitsOf p _) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem word_bit (x : Bits n) (i : Fin n) : (Source.word x).getLsbD i = x i := by
  rw [Source.word, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD]

theorem latch_eval (x : Source.Position p → Bool) :
    Source.fill (Source.ciphertext x) = x := by
  funext k
  rcases k with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,b⟩
  · rw [Source.fill,Source.ciphertext,BitVec.ofFin_toFin,word_bit]
  · rw [Source.fill,Source.ciphertext,BitVec.ofFin_toFin,word_bit]
  · have getByte (a : Fin p.saltBytes → UInt8) : (Vector.ofFn a).get i = a i := by
      simp [Vector.get]; exact congrArg a (Fin.ext rfl)
    rw [Source.fill,Source.ciphertext,getByte]
    exact word_bit (fun j => x (.inr (.inr (i,j)))) b

def saltIndex (i : Fin (8*n)) := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 8 n) i)

theorem saltIndex_eval (ct : Source.Cipher p) (i : Fin (8*p.saltBytes)) :
    Source.fill ct (.inr (.inr (saltIndex i))) = bytes _ ct.2 i := by
  have eq : byteIndex (saltIndex i).1 (saltIndex i).2 = i := by
    apply Fin.ext
    change (finProdFinEquiv (saltIndex i)).val = i.val
    rw [saltIndex,Equiv.apply_symm_apply,Fin.val_cast]
  exact (byteIndex_eval ct.2 (saltIndex i).1 (saltIndex i).2).symm.trans (congrArg _ eq)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
