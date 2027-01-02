import MatRowCache
import SecurityProofs.Figure5.Wire
import Mathlib.Data.List.OfFn

/-! Preprocessing at the bit interface. A row call copies the public
seed and a one-hot row index into the address port, XORs one response
into its final destination, then clears the address. Only the external
row XOR is an oracle instruction. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7500
variable {p : Profile} {u : ℕ}
open Arithmetic QROM

def addressBits (p : Profile) := 8*16 + p.n

def rowPrice (p : Profile) := 2*addressBits p + 1

namespace Port

abbrev Input (p : Profile) := Location (Ietf.Bytes 16) p.n
abbrev Addr (p : Profile) := Word (addressBits p)
abbrev Target (p : Profile) := Fin p.n → Algebraic.Residue p.d

def addressList (p : Profile) (x : Input p) :=
  Figure5Wire.field x.1 ++ List.ofFn (fun i : Fin p.n => decide (x.2 = i))

theorem list_length (x : Input p) : (addressList p x).length = addressBits p := by
  rw [addressList,List.length_append,Figure5Wire.field_length,List.length_ofFn,addressBits]

def encode (p : Profile) (x : Input p) : Addr p :=
  fun i => (addressList p x).get (Fin.cast (list_length x).symm i)

theorem encode_list (x : Input p) : List.ofFn (encode p x) = addressList p x := by
  apply List.ext_getElem
  · rw [List.length_ofFn,list_length]
  · intro i h k
    rw [List.getElem_ofFn]
    rfl

theorem injective (p : Profile) : Function.Injective (encode p) := by
  intro x y eq
  have h := congrArg List.ofFn eq
  rw [encode_list,encode_list,addressList,addressList] at h
  obtain ⟨hs,hi⟩ := List.append_inj h
    ((Figure5Wire.field_length x.1).trans (Figure5Wire.field_length y.1).symm)
  refine Prod.ext (Figure5Wire.field_inj _ hs) ?_
  simpa using congrFun (List.ofFn_injective hi) y.2

/-- Define the external port on the whole bit register, with zero response
outside the set of valid requests. -/
def value (A : Oracle p) : Addr p → Word (p.n*p.d) :=
  Function.extend (encode p) (answer (rows A)) (fun _ _ => false)

theorem valid (A : Oracle p) (x : Input p) :
    value A (encode p x) = answer (rows A) x :=
  (injective p).extend_apply _ _ _

def toggle (b : Bool) : Circuit (Unit × Bool) :=
  let f := fun a : Unit × Bool => (a.1, a.2 ^^ b)
  ⟨Function.Involutive.toPerm f (by rintro ⟨_,_⟩; simp [f]),1,0⟩

def put {w : ℕ} (a : Word w) : Circuit (Word w) :=
  let e : Word w ≃ Unit × Word w :=
    ⟨fun x => ((),x), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  Circuit.relabel e (Circuit.bank w fun i => toggle (a i))

theorem put_apply {w : ℕ} (a z : Word w) :
    (put a).perm z = wordXor z a :=
  congrArg Prod.snd (Circuit.bank_apply (fun i => toggle (a i)) () z (wordXor z a) (fun _ => rfl))

theorem put_cost {w : ℕ} (a : Word w) :
    (put a).gates = w ∧ (put a).aux ≤ 0 := by
  have h := Circuit.bank_cost (fun i => toggle (a i)) 1 0 (fun _ => ⟨rfl,le_rfl⟩)
  rw [Nat.mul_one] at h
  exact h

def request (A : Oracle p) : Circuit (Addr p × Target p) :=
  let e : (Addr p × Target p) ≃ Basis (Addr p) Unit (p.n*p.d) :=
    ⟨fun x => (x.1,rowCode p.d p.n x.2,()),fun x => (x.1,(rowCode p.d p.n).symm x.2.1),
     fun _ => by simp,fun _ => by simp⟩
  Circuit.relabel e ⟨xorPerm (value A),1,0⟩

theorem request_eq (A : Oracle p) (x : Input p) (z : Target p) :
    (request A).perm (encode p x,z) =
      (encode p x,fun j => z j ^^^ A x.1 x.2 j) := by
  change (encode p x,(rowCode p.d p.n).symm (wordXor (rowCode p.d p.n z)
    (value A (encode p x)))) = _
  rw [valid]
  exact Prod.ext rfl (readRow_apply (rows A) x.1 x.2 z)

def transfer (A : Oracle p) (x : Input p) :=
  let copy := (put (encode p x)).left (Target p)
  (copy.seq (request A)).seq copy

def blank (p : Profile) : Addr p := fun _ => false

theorem transfer_clean (A : Oracle p) (x : Input p) (z : Target p) :
    (transfer A x).perm (blank p,z) =
      (blank p,fun j => z j ^^^ A x.1 x.2 j) := by
  have clear (a : Addr p) : wordXor (blank p) a = a := by funext i; simp [wordXor,blank]
  rw [transfer,Circuit.seq_apply,Circuit.seq_apply,Circuit.left_apply _ (blank p) z,put_apply,
    clear,request_eq,Circuit.left_apply,put_apply]
  refine Prod.ext ?_ rfl
  funext i
  simp [wordXor,blank]

theorem transfer_cost (A : Oracle p) (x : Input p) :
    (transfer A x).gates = rowPrice p ∧ (transfer A x).aux ≤ 0 := by
  have h := put_cost (encode p x)
  change (put _).gates + 1 + (put _).gates = _ ∧ max (max (put _).aux 0) (put _).aux ≤ 0
  rw [h.1,rowPrice]
  exact ⟨by omega,max_le (max_le h.2 le_rfl) h.2⟩

def fill (A : Oracle p) (pk : Fin u → Pub p) : Circuit (Addr p × Bank u p.d p.n) :=
  Circuit.bank u fun i => Circuit.bank p.n fun j => transfer A ((pk i).seedA,j)

theorem fill_apply (A : Oracle p) (pk : Fin u → Pub p) (z : Bank u p.d p.n) :
    (fill A pk).perm (blank p,z) =
      (blank p,fun i => xorMat (z i) (registered A pk i)) := by
  refine Circuit.bank_apply _ _ _ _ fun i => Circuit.bank_apply _ _ _ _ fun j => ?_
  exact transfer_clean A ((pk i).seedA,j) (z i j)

theorem fill_clean (A : Oracle p) (pk : Fin u → Pub p) :
    (fill A pk).perm (blank p,empty p u) = (blank p,registered A pk) := by
  rw [fill_apply]
  refine Prod.ext rfl ?_
  funext i j k
  exact Words.zeroXor _

theorem fill_cost (A : Oracle p) (pk : Fin u → Pub p) :
    (fill A pk).gates = u*p.n*rowPrice p ∧ (fill A pk).aux ≤ 0 := by
  rw [Nat.mul_assoc]
  exact Circuit.bank_cost _ _ _ fun _ => Circuit.bank_cost _ _ _ fun _ => transfer_cost _ _

end Port
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
