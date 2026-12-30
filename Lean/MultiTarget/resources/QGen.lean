import IndexEncryption
import QMatrix
import QSample
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Reversible public matrix expansion

One AES block or SHAKE128 row is held at a time. The seed wires are
read-only controls. The input counter is a static constant, so writing
and clearing it use at most two X gates per counter bit. The interface
charges reversible public primitive calls separately from local gates.
-/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
variable {d n r c : ℕ}
open Frodo
open Frodo.KEM (Profile Generator)
namespace MatrixGen

def width (n : ℕ) : Generator → ℕ
  | .aes => 8
  | .shake => n

def count (n : ℕ) : Generator → ℕ
  | .aes => n/8
  | .shake => 1

def counter : Generator → ℕ
  | .aes => 128
  | .shake => 16

abbrev size (p : Profile) := width p.n p.generator
abbrev groups (p : Profile) := count p.n p.generator
abbrev Buffer (p : Profile) := Ietf.Bytes (2*size p)

theorem group_size (p : Profile) : groups p * size p = p.n := by
  unfold groups size
  cases p.generator with
  | shake => simp [width,count]
  | aes =>
    simp only [width,count,Profile.n]
    cases p.level <;> decide

/-- The public service uses either a single 16-byte AES-128 block or a
2n-byte row. Arguments i and j are static circuit indices. -/
def response (n : ℕ) (base : Ietf.Primitives) (s : Ietf.Bytes 16) (i j : ℕ) :
    (g : Generator) → Ietf.Bytes (2 * width n g)
  | .aes => base.aes128 s (Ietf.aesCounter i (8*j))
  | .shake => base.shake .shake128 (Ietf.le16 i ++ Ietf.octets s) (2*n)

def toggle (data x : Ietf.Bytes n) : Ietf.Bytes n :=
  Vector.ofFn fun i => UInt8.ofBitVec ((x.get i).toBitVec ^^^ (data.get i).toBitVec)

theorem toggle_inv (data : Ietf.Bytes n) : Function.Involutive (toggle data) := by
  intro x
  ext i hi
  simp [toggle,BitVec.xor_assoc]
  rfl

def empty (n : ℕ) : Ietf.Bytes n := Vector.replicate n 0

theorem toggle_empty (data : Ietf.Bytes n) : toggle data (empty n) = data := by
  ext i hi
  simp [toggle,empty,Vector.get]

/-- Pointwise XOR is a bank of d CNOTs. The low d bits of the two
little-endian bytes are selected entirely by the wire layout. -/
def selectWord (d : ℕ) (data : Ietf.Bytes n) (j : ℕ) : Residue d :=
  ((SampleCells.little data j).setWidth d).toFin

theorem selectWord_eq (p : Profile) (data : Ietf.Bytes n) (j : ℕ) :
    selectWord p.d data j = (BitVec.ofNat p.d (Ietf.read16 data j)).toFin := by
  have hd : p.d ≤ 16 := by unfold Profile.d; cases p.level <;> decide
  rw [selectWord, SampleCells.little_eq, BitVec.setWidth_ofNat_of_le hd]

abbrev Group (d n : ℕ) := Fin n → Residue d

def copy (d n : ℕ) : Circuit (Ietf.Bytes (2*n) × Group d n) :=
  let f : Ietf.Bytes (2*n) × Group d n → Ietf.Bytes (2*n) × Group d n :=
    fun (x,z) => (x,fun j => z j ^^^ selectWord d x j.val)
  ⟨Function.Involutive.toPerm f (by
    rintro ⟨x,z⟩
    simp only [f,resXor_cancel]), n*d, 0⟩

/-- Count one public call with weight q. Reserve the counter once.
The first call includes writing the counter and the second erases it. -/
def request (data : Ietf.Bytes n) (bits q : ℕ) : Circuit (Ietf.Bytes n) :=
  ⟨(toggle_inv data).toPerm _,bits+q,bits⟩

def transfer (d n bits q : ℕ) (data : Ietf.Bytes (2*n)) :=
  let call := (request data bits q).left (Group d n)
  (call.seq (copy d n)).seq call

theorem transfer_clean (bits q : ℕ) (data : Ietf.Bytes (2*n)) (z : Group d n) :
    (transfer d n bits q data).perm (empty (2*n),z) =
      (empty (2*n),fun j => z j ^^^ selectWord d data j.val) := by
  change (toggle data (toggle data (empty (2*n))),
    fun j => z j ^^^ selectWord d (toggle data (empty (2*n))) j.val) = _
  rw [toggle_inv data _,toggle_empty]

theorem transfer_cost (d n bits q : ℕ) (data : Ietf.Bytes (2*n)) :
    (transfer d n bits q data).gates = bits+q+n*d+(bits+q) ∧
    (transfer d n bits q data).aux ≤ bits :=
  ⟨rfl,max_le (max_le le_rfl (Nat.zero_le _)) le_rfl⟩

def route (p : Profile) : Fin (groups p) × Fin (size p) ≃ Fin p.n :=
  finProdFinEquiv.trans (finCongr (group_size p))

abbrev Blocks (p : Profile) := Fin p.n → Fin (groups p) → Group p.d (size p)

def pack (p : Profile) : Mat p.d p.n p.n ≃ Blocks p where
  toFun z := fun i j k => z i (route p (j,k))
  invFun z := fun i j => z i ((route p).symm j).1 ((route p).symm j).2
  left_inv z := by funext i j; simp
  right_inv z := by funext i j k; simp

variable (p : Profile) (base : Ietf.Primitives) (s : Ietf.Bytes 16)

def expanded (q : ℕ) : Circuit (Buffer p × Blocks p) :=
  Circuit.bank p.n fun i => Circuit.bank (groups p) fun j =>
    transfer p.d (size p) (counter p.generator) q
      (response p.n base s i.val j.val p.generator)

theorem expanded_clean (q : ℕ) (z : Blocks p) :
    (expanded p base s q).perm (empty (2*size p),z) =
      (empty (2*size p),fun i j k => z i j k ^^^
        selectWord p.d (response p.n base s i.val j.val p.generator) k.val) :=
  Circuit.bank_apply _ _ _ _ fun _ => Circuit.bank_apply _ _ _ _ fun _ => transfer_clean _ _ _ _

def circuit (q : ℕ) : Circuit (Buffer p × Mat p.d p.n p.n) :=
  Circuit.relabel ((Equiv.refl _).prodCongr (pack p)) (expanded p base s q)

theorem word_eq (i j : Fin p.n) :
    selectWord p.d
      (response p.n base s i.val ((route p).symm j).1.val p.generator)
      ((route p).symm j).2.val = AlgebraicIetf.ofWords (Ietf.Gen p base s) i j := by
  rw [selectWord_eq]
  have h₁ : ((route p).symm j).1.val = j.val / size p := rfl
  have h₂ : ((route p).symm j).2.val = j.val % size p := rfl
  rw [h₁,h₂]
  cases hg : p.generator <;>
    simp [response,size,width,hg,AlgebraicIetf.ofWords,Ietf.Gen,Ietf.asMatrix,
      Ietf.genTable,Ietf.tabulate,Nat.mod_eq_of_lt j.isLt]

theorem circuit_clean (q : ℕ) (z : Mat p.d p.n p.n) :
    (circuit p base s q).perm (empty (2*size p),z) =
      (empty (2*size p),fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.Gen p base s) i j) := by
  change ((Equiv.refl (Buffer p)).prodCongr (pack p)).symm
    ((expanded p base s q).perm (empty (2*size p),pack p z)) = _
  rw [expanded_clean]
  refine Prod.ext rfl ?_
  funext i j
  change z i (route p (((route p).symm j).1,((route p).symm j).2)) ^^^
    selectWord p.d (response p.n base s i.val ((route p).symm j).1.val p.generator)
      ((route p).symm j).2.val = _
  rw [word_eq, Prod.mk.eta, Equiv.apply_symm_apply]

end MatrixGen
open MatrixGen

def genCalls (p : Profile) :=
  2*Figure5Matching.Resources.Indexed.Encryption.genCalls p

def genGates (p : Profile) :=
  p.n*p.n*p.d + 2*counter p.generator*(p.n*groups p)

def genScratch (p : Profile) := 8*(2*size p) + counter p.generator

variable (p : Profile) (base : Ietf.Primitives) (s : Ietf.Bytes 16) (z : Mat p.d p.n p.n)

def genXor : Mat p.d p.n p.n :=
  ((circuit p base s 0).perm (MatrixGen.empty (2*size p),z)).2

theorem genXor_eq :
    genXor p base s z =
      fun i j => z i j ^^^ AlgebraicIetf.ofWords (Ietf.Gen p base s) i j := by
  rw [genXor,circuit_clean]

theorem genXor_inv : genXor p base s (genXor p base s z) = z := by
  rw [genXor_eq,genXor_eq]
  funext i j
  exact resXor_cancel _ _

theorem genCalls_eq : genCalls p = 2*(p.n*groups p) := by
  unfold genCalls Figure5Matching.Resources.Indexed.Encryption.genCalls groups
  cases p.generator <;> simp [count]

theorem genCost (q : ℕ) :
    (circuit p base s q).gates = genGates p + genCalls p*q ∧
    8*(2*size p) + (circuit p base s q).aux ≤ genScratch p := by
  let t := counter p.generator
  have h : (expanded p base s q).gates = p.n*(groups p*(t+q+size p*p.d+(t+q))) ∧
      (expanded p base s q).aux ≤ t :=
    Circuit.bank_cost _ _ _ fun _ =>
      Circuit.bank_cost _ _ _ fun _ => transfer_cost _ _ _ _ _
  refine ⟨h.1.trans ?_,Nat.add_le_add (Nat.le_refl _) h.2⟩
  unfold genGates t
  rw [genCalls_eq]
  calc
    _ = p.n*(groups p*size p)*p.d + 2*counter p.generator*(p.n*groups p) +
        2*(p.n*groups p)*q := by ring
    _ = _ := by rw [group_size]

end Frodo.Security.SeedOnly.UniformGate.Arithmetic
