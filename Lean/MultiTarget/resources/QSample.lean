import QSampleCells

/-! Clean matrix writes from the expansion and message wires. The two
byte reads of a noise word and the message chunk bits use fixed offsets.
They are wire selections. No data-dependent address is needed. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Algebraic
open Frodo.KEM (Profile)
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
variable {d n : ℕ}

open Threshold
open private Frodo.Encoding.atD from Common.Encoding
namespace SampleCells

def little (x : Ietf.Bytes n) (j : ℕ) : BitVec 16 :=
  (Ietf.byteAt x (2*j+1)).toBitVec ++ (Ietf.byteAt x (2*j)).toBitVec

theorem little_eq (x : Ietf.Bytes n) (j : ℕ) :
    little x j = BitVec.ofNat 16 (Ietf.read16 x j) := by
  apply BitVec.eq_of_toNat_eq
  have low := (Ietf.byteAt x (2*j)).toNat_lt
  have high := (Ietf.byteAt x (2*j+1)).toNat_lt
  rw [little,BitVec.toNat_append,UInt8.toNat_toBitVec,UInt8.toNat_toBitVec,
    ←Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq,BitVec.toNat_ofNat,Ietf.read16]
  omega

def wireChunk (p : Profile) (m : Field p) (k : Fin 64) (i : ℕ) :=
  let j := p.b*k.val+i
  (Ietf.byteAt m (j/8)).toBitVec.getLsbD (j%8)

theorem wireChunk_eq (p : Profile) (m : Field p) (k : Fin 64) (i : ℕ) (hi : i < p.b) :
    wireChunk p m k i = (Ietf.messageChunk p m k).getLsbD i := by
  rw [Ietf.messageChunk,Encoding.messageWord,Encoding.bit_bitsLE _ hi]
  simp only [wireChunk,Frodo.Encoding.atD,Ietf.byteAt,Profile.secBytes]
  by_cases h : (p.b*k.val+i)/8 < 8*p.b <;> simp only [h,↓reduceDIte] <;> rfl

def message (p : Profile) (m : Field p) (k : Fin 64) (z : BitVec p.d) : BitVec p.d :=
  Encoding.bitsLE p.d fun i =>
    if p.d-p.b ≤ i then z.getLsbD i ^^ wireChunk p m k (i-(p.d-p.b)) else z.getLsbD i

theorem message_eq (p : Profile) (m : Field p) (k : Fin 64) (z : BitVec p.d) :
    message p m k z = z ^^^ Ietf.ec p (Ietf.messageChunk p m k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [message,Encoding.bit_bitsLE _ hi,BitVec.getLsbD_xor,Ietf.ec,
    Encoding.encode,←Nat.shiftLeft_eq,BitVec.getLsbD_ofNat,Nat.testBit_shiftLeft]
  by_cases h : p.d-p.b ≤ i
  · rw [ite_eq_left h,wireChunk_eq _ _ _ _ (by omega)]
    simp only [hi,h,decide_true,Bool.true_and]
    rfl
  · simp [hi,h]

theorem high_count (p : Profile) :
    (Finset.Ico (p.d-p.b) p.d).card = p.b := by
  rw [Nat.card_Ico]
  unfold Profile.d Profile.b
  cases p.level <;> decide

theorem xor_word (v : Residue d) (x : BitVec d) :
    BitVec.ofFin v ^^^ x = BitVec.ofFin (v ^^^ x.toFin) :=
  congrArg BitVec.ofFin (BitVec.toFin_xor (BitVec.ofFin v) x)

end SampleCells

def noiseGates (p : Profile) (r c : ℕ) := r*c*(p.thresholds.length*(90+2*p.d))

/-- Fifteen ladder bits and the initial constant zero. -/
def noiseScratch (_ : Profile) := 16

def noiseRun (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ)
    (z : Mat p.d r c) (tmp : Bank 15) :=
  SampleCells.run (fun i j =>
    Threshold.sample p (SampleCells.little raw (off+i.val*c+j.val))) z tmp

theorem noiseRun_clean (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) (z : Mat p.d r c) :
    noiseRun p raw off r c z (clear 15) =
      (fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw off p.d r c) i j,
       clear 15,r*c*budget p.d p.thresholds) := by
  apply SampleCells.run_clean
  intro i j v
  rw [SampleCells.little_eq,sample_clean,SampleCells.xor_word]
  rfl

theorem noiseRun_bound (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) (z : Mat p.d r c) :
    (noiseRun p raw off r c z (clear 15)).2.2 ≤ noiseGates p r c := by
  rw [noiseRun_clean]
  exact Nat.mul_le_mul_left _ (budget_le _ _)

def noiseXor (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) (z : Mat p.d r c) :=
  (noiseRun p raw off r c z (clear 15)).1

theorem noiseXor_eq (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) (z : Mat p.d r c) :
    noiseXor p raw off r c z =
      fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw off p.d r c) i j := by
  rw [noiseXor,noiseRun_clean]

theorem noiseXor_inv (p : Profile) (raw : Ietf.Bytes n) (off r c : ℕ) (z : Mat p.d r c) :
    noiseXor p raw off r c (noiseXor p raw off r c z) = z := by
  rw [noiseXor_eq,noiseXor_eq]
  funext i j
  exact SampleCells.cancel _ _

def encodeGates (p : Profile) := 8*8*p.b
def encodeScratch (_ : Profile) := 0

def encodeRun (p : Profile) (m : Field p) (z : Mat p.d 8 8) (tmp : Bank 0) :=
  SampleCells.run (fun i j dst bank =>
    (SampleCells.message p m (Ietf.cellIndex i j) dst,bank,(Finset.Ico (p.d-p.b) p.d).card)) z tmp

theorem encodeRun_clean (p : Profile) (m : Field p) (z : Mat p.d 8 8) :
    encodeRun p m z (clear 0) =
      (fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.Encode p m) i j,
       clear 0,encodeGates p) := by
  apply SampleCells.run_clean
  intro i j v
  rw [SampleCells.high_count,SampleCells.message_eq,SampleCells.xor_word]
  rfl

def encodeXor (p : Profile) (m : Field p) (z : Mat p.d 8 8) :=
  (encodeRun p m z (clear 0)).1

theorem encodeXor_eq (p : Profile) (m : Field p) (z : Mat p.d 8 8) :
    encodeXor p m z = fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.Encode p m) i j := by
  rw [encodeXor,encodeRun_clean]

theorem encodeXor_inv (p : Profile) (m : Field p) (z : Mat p.d 8 8) :
    encodeXor p m (encodeXor p m z) = z := by
  rw [encodeXor_eq,encodeXor_eq]
  funext i j
  exact SampleCells.cancel _ _

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
