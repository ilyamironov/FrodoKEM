import QOwner
import QExtract

/-! Resolve the digest owner, copy that public key into a separate bank,
scan the encrypted rows, then undo both copies and the owner search.
The digest and key banks are read-only inputs. All addresses in the
routing circuits are static, including on a coherent user selection. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.QSelected
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8800
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 450
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c a w n : ℕ}

def wires (x : BitVec w) : Bits w := fun k => x.getLsbD k

def pack (f : Bits w) := Encoding.bitsLE w (fun i => if h : i < w then f ⟨i,h⟩ else false)

theorem pack_wires (x : BitVec w) : pack (wires x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pack,Encoding.bit_bitsLE _ hi,dite_eq_left hi]
  rfl

/-- One Toffoli per user per target wire. -/
def fetchWord (f : Fin u → BitVec w) (sel : Bits u) (dst : BitVec w) :=
  pack (Owner.mux (fun i => wires (f i)) sel (List.finRange u) (wires dst))

theorem fetchWord_eq (f : Fin u → BitVec w) (j : Fin u) (dst : BitVec w) :
    fetchWord f (Owner.hot j) dst = dst ^^^ f j := by
  rw [fetchWord,Owner.mux_eq]
  have he : QROM.wordXor (wires dst) (wires (f j)) = wires (dst ^^^ f j) := by
    funext i; simp only [QROM.wordXor,wires,BitVec.getLsbD_xor]
  rw [he,pack_wires]

theorem fetchWord_inv (f : Fin u → BitVec w) (j : Fin u) (dst : BitVec w) :
    fetchWord f (Owner.hot j) (fetchWord f (Owner.hot j) dst) = dst := by
  rw [fetchWord_eq,fetchWord_eq,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def fetchBytes (f : Fin u → Ietf.Bytes n) (sel : Bits u) (dst : Ietf.Bytes n) : Ietf.Bytes n :=
  Vector.ofFn fun k =>
    UInt8.ofBitVec (fetchWord (fun i => ((f i).get k).toBitVec) sel (dst.get k).toBitVec)

def zero (n : ℕ) : Ietf.Bytes n := Vector.replicate n 0

theorem fetchBytes_zero (f : Fin u → Ietf.Bytes n) (j : Fin u) :
    fetchBytes f (Owner.hot j) (zero n) = f j := by
  apply Vector.ext
  intro k h
  simp [fetchBytes,Vector.get,zero,fetchWord_eq]

theorem fetchBytes_inv (f : Fin u → Ietf.Bytes n) (j : Fin u) (dst : Ietf.Bytes n) :
    fetchBytes f (Owner.hot j) (fetchBytes f (Owner.hot j) dst) = dst := by
  apply Vector.ext
  intro k h
  simp [fetchBytes,Vector.get]
  erw [fetchWord_inv]
  rfl

def emptyKey (p : Profile) : Pub p := ⟨zero 16,fun _ _ => 0⟩

def fetch (keys : Fin u → Pub p) (sel : Bits u) (dst : Pub p) : Pub p :=
  ⟨fetchBytes (n := 16) (fun i => (keys i).seedA) sel dst.seedA,
   fun r s => (fetchWord (fun i => BitVec.ofFin ((keys i).B r s))
     sel (BitVec.ofFin (dst.B r s))).toFin⟩

theorem fetch_zero (keys : Fin u → Pub p) (j : Fin u) :
    fetch keys (Owner.hot j) (emptyKey p) = keys j := by
  have h (f : Fin u → BitVec p.d) :
      fetchWord f (Owner.hot j) (BitVec.ofFin (0 : Algebraic.Residue p.d)) = f j := by
    rw [fetchWord_eq]; exact BitVec.zero_xor
  simp only [fetch,emptyKey,h,BitVec.toFin_ofFin]
  erw [fetchBytes_zero (n := 16) (fun i => (keys i).seedA) j]

theorem fetch_inv (keys : Fin u → Pub p) (j : Fin u) (dst : Pub p) :
    fetch keys (Owner.hot j) (fetch keys (Owner.hot j) dst) = dst := by
  simp only [fetch,BitVec.ofFin_toFin,fetchWord_inv,BitVec.toFin_ofFin]
  erw [fetchBytes_inv (n := 16) (fun i => (keys i).seedA) j dst.seedA]

variable [NeZero u] [LinearOrder (Derive p)]

def keyWidth (p : Profile) := 8*16 + p.n*8*p.d
def routeGates (p : Profile) (u : ℕ) :=
  2*Owner.gates p u + 2*u*(keyWidth p + 8*p.secBytes)

def gates (p : Profile) (u a n q : ℕ) := routeGates p u + QExtract.work p a n q

def scratch (p : Profile) (u n : ℕ) :=
  Owner.scratch p u + u + keyWidth p + 8*p.secBytes + QExtract.scratch p n

structure Result (p : Profile) (a u : ℕ) where
  answer : Val a → Bool
  flags : List (Bool × Bool)
  key : Pub p
  digest : Field p
  owner : Bits u
  work : ℕ

def run (base : Ietf.Primitives) (T : Table p) (keys : Fin u → Pub p) (f : Fin u → Field p)
    (sel : Bits u) (ct : Body p) (s : Salt p) (cx : Address (Derive p) a) (q n : ℕ)
    (rs : List (RowCheck.SlotRow p)) (dst : Val a → Bool) : Result p a u :=
  let who := Owner.route p f sel (PortGate.blank _)
  let pk := fetch keys who.answer (emptyKey p)
  let dg := fetchBytes (n := p.secBytes) f sel (zero _)
  let y := QExtract.extract base T pk ct s cx q dg (n+2) rs false dst
  let tmp := fetch keys who.answer pk
  let d := fetchBytes (n := p.secBytes) f sel dg
  let done := Owner.route p f sel who.answer
  ⟨y.answer,y.scratch,tmp,d,done.answer,who.work + done.work +
    2*u*(keyWidth p + 8*p.secBytes) + y.work⟩

omit [LinearOrder (Derive p)] in
private theorem route_zero (f : Fin u → Field p) (j : Fin u) :
    (Owner.route p f (Owner.hot j) (PortGate.blank _)).answer =
      Owner.hot (Wire.digestOwner p f (f j)) := by
  rw [Owner.route_eq]
  funext k
  simp [QROM.wordXor,PortGate.blank]

omit [LinearOrder (Derive p)] in
private theorem route_inv (f : Fin u → Field p) (j : Fin u) :
    (Owner.route p f (Owner.hot j)
      (Owner.route p f (Owner.hot j) (PortGate.blank _)).answer).answer =
      PortGate.blank _ := Owner.search_inv ..

theorem run_eq (base : Ietf.Primitives) (T : Table p) (keys : Fin u → Pub p)
    (f : Fin u → Field p) (i : Fin u) (ct : Body p) (s : Salt p)
    (cx : Address (Derive p) a) (q n : ℕ) (rs : List (RowCheck.SlotRow p)) (dst : Val a → Bool) :
    let pk := keys (Wire.digestOwner p f (f i))
    let y := QExtract.extract base T pk ct s cx q (f i) (n+2) rs false dst
    run base T keys f (Owner.hot i) ct s cx q n rs dst =
      ⟨y.answer,y.scratch,emptyKey p,zero _,PortGate.blank _,routeGates p u+y.work⟩ := by
  intro pk y
  have wc (out : Bits u) : (Owner.route p f (Owner.hot i) out).work = Owner.gates p u := by
    rw [Owner.route_eq]
  unfold run
  dsimp only
  rw [route_inv, wc, wc, route_zero, fetch_inv]
  erw [fetchBytes_inv (n := p.secBytes) f i (zero _)]
  rw [fetch_zero]
  erw [fetchBytes_zero (n := p.secBytes) f i]
  rw [←two_mul]
  rfl

local notation "J" => GHS5.Slot u c

/-- The controller's encryption map is defined by this same first digest
owner. No uniqueness assumption is required. -/
def view (base : Ietf.Primitives) (T : Table p) (keys : Fin u → Pub p) (g : G₁ p)
    (fb : Fin u → Field p) (salt : J → Salt p) (aux : Shared.Coins p u c) (body : J → Body p) :=
  let dig := g ∘ keys
  let enc := fun x => (pke p (primitives p base T)).encrypt (keys (Wire.digestOwner p dig x))
  Transport.context dig fb enc TwoMarks.pad salt aux body

theorem first (base : Ietf.Primitives) (T : Table p) (keys : Fin u → Pub p) (g : G₁ p)
    (fb : Fin u → Field p) (salt : J → Salt p) (aux : Shared.Coins p u c) (body : J → Body p)
    (i : Fin u) (ct : Body p) (s : Salt p) (cx : Address (Derive p) a)
    (q : ℕ) {Z : Type} [Fintype Z] (z : Z) (n : ℕ)
    (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ n+2)
    (dst : Val a → Bool) :
    let V := view base T keys g fb salt aux body
    let rs := (QuantumSparseStorage.encode db).val
    run base T keys (g ∘ keys) (Owner.hot i) ct s cx q n rs dst =
      ⟨fun j => dst j ^^ value cx.encode (Transport.select V i ct s (z,db)) j,
       List.replicate (n+2) (false,false),emptyKey p,zero _,PortGate.blank _,gates p u a n q⟩ := by
  intro V rs
  let pk := keys (Wire.digestOwner p (g ∘ keys) ((g ∘ keys) i))
  have h := QExtract.first base T pk V i ct s (fun _ _ => rfl) cx q z n db cap dst
  rw [run_eq]
  congr 1
  · exact h.1
  · exact h.2.1
  · exact congrArg (fun t => routeGates p u + t) h.2.2

/-- The key bank contains sixteen seed bytes and the n by eight public
matrix. One route and its inverse access the same set of physical wires. -/
theorem key_width (p : Profile) :
    Fintype.card ((Fin 16 × Fin 8) ⊕ ((Fin p.n × Fin 8) × Fin p.d)) = keyWidth p := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,keyWidth]

/-- Include the sparse database and answer wires. The user's request,
the public keys, their digests and the ciphertext are read-only inputs. -/
def bits (p : Profile) (u a n : ℕ) :=
  Owner.scratch p u + u + keyWidth p + 8*p.secBytes + QExtract.bits p a n

theorem space (p : Profile) (u a n : ℕ) :
    bits p u a n =
      (n+2)*(a+8*p.seedSEBytes+2) + (a+1) + scratch p u n := by
  unfold bits QExtract.bits scratch
  ring

open Simulation

theorem polynomial (p : Profile) {users address slots fee : ℕ → ℕ}
    (hu : Poly users) (ha : Poly address) (hn : Poly slots) (hq : Poly fee) :
    Poly (fun j => gates p (users j) (address j) (slots j) (fee j)) ∧
    Poly (fun j => bits p (users j) (address j) (slots j)) := by
  have cost := QExtract.polynomial p ha hn hq
  have owner := ((((Poly.const 2).mul hu).mul (Poly.const (Owner.width p))).add
      (hu.mul (Poly.const (Owner.stepGates (Owner.width p))))).add (Poly.const 4)
  have route := ((Poly.const 2).mul owner).add
    (((Poly.const 2).mul hu).mul (Poly.const (keyWidth p + 8*p.secBytes)))
  have tmp := ((Poly.const (2*Owner.width p)).add ((Poly.const 2).mul hu)).add (Poly.const 2)
  exact ⟨route.add cost.1,
    (((tmp.add hu).add (Poly.const (keyWidth p))).add (Poly.const (8*p.secBytes))).add cost.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic.QSelected
