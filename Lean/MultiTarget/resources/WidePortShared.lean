import WidePort
import RouteReadBits

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q a b : ℕ}
open private StructPort.Measured.bit_at from RouteReadBits

/-! A tagged expansion query uses the tag and a single seed as its
active address. Two CNOTs and one Toffoli per bit move the selected
seed into that lane. The inactive seed is retained even if nonzero. -/
namespace Switch

inductive Gate | fan | mix

def act (c : Bool) (x : Bool × Bool) : Gate → Bool × Bool
  | .fan => (x.1,x.2 ^^ x.1)
  | .mix => (x.1 ^^ (c && x.2),x.2)

def pattern : List Gate := [.fan,.mix,.fan]

def bitPair (c u v : Bool) := pattern.foldl (act c) (u,v)

theorem bit_ok (c u v : Bool) : bitPair c u v = if c then (v,u) else (u,v) := by
  cases c <;> cases u <;> cases v <;> rfl

def run (c : Bool) (x y : Bits n) :=
  let f := fun i => bitPair c (x i) (y i)
  ((fun i => (f i).1),(fun i => (f i).2))

theorem apply_run (c : Bool) (x y : Bits n) :
    run c x y = if c then (y,x) else (x,y) := by
  cases c <;> simp [run,bit_ok]

theorem clean (c : Bool) (x y : Bits n) :
    run c (run c x y).1 (run c x y).2 = (x,y) ∧
      2*pattern.length*n = 6*n := by
  cases c <;> simp [apply_run,pattern]

/-- The seed decoder is a static grouping of successive low-endian bits
into octets. It does not search for a preimage of an encoded address. -/
def group (x : Bits (8*n)) : Ietf.Bytes n :=
  Vector.ofFn fun j =>
    let row := fun i : Fin 8 => x ⟨i.val+8*j.val,by omega⟩
    UInt8.ofBitVec ((BitVec.ofBoolListLE (List.ofFn row)).cast List.length_ofFn)

theorem bytes_group (x : Bits (8*n)) : bytes n (group x) = x := by
  funext i
  let j : Fin n := ⟨i.val/8,by omega⟩
  let r : Fin 8 := ⟨i.val%8,by omega⟩
  have e : i.val = r.val+8*j.val := by dsimp [j,r]; omega
  have h := StructPort.Measured.bit_at (Ietf.octets (group x)) j.val (by simp [Ietf.octets]) r
  have len : i.val < (Figure5Wire.field (group x)).length := by simp
  rw [← e] at h
  change (Figure5Wire.field (group x))[i.val]? = some _ at h
  rw [List.getElem?_eq_getElem len] at h
  refine (Option.some.inj h).trans ?_
  simp [Ietf.octets,group,r.isLt]
  rw [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
  exact congrArg x (Fin.ext e.symm)

theorem group_bytes (s : Ietf.Bytes n) : group (bytes n s) = s :=
  (bytes n).injective (bytes_group _)

abbrev Lane (p : Profile) := Bits (8*p.seedSEBytes)
def front (p : Profile) : Bits 1 × Lane p × Lane p ≃ Bits (keyBits p) :=
  ((Equiv.refl _).prodCongr concat).trans concat

def send (p : Profile) : Shared.Address p × Lane p → Bits (keyBits p)
  | (.inl a,z) => front p (fun _ => false,run false (bytes _ a) z)
  | (.inr a,z) => front p (fun _ => true,run true (bytes _ a) z)

def receive (p : Profile) (v : Bits (keyBits p)) : Shared.Address p × Lane p :=
  let u := (front p).symm v
  let tag := u.1 0
  let r := run tag u.2.1 u.2.2
  (if tag then .inr (group r.1) else .inl (group r.1),r.2)

def address (p : Profile) : Shared.Address p × Lane p ≃ Bits (keyBits p) where
  toFun := send p
  invFun := receive p
  left_inv := by
    rintro ⟨s|s,z⟩ <;> simp [send,receive,apply_run,group_bytes]
  right_inv := by
    intro x
    obtain ⟨⟨t,l,r⟩,rfl⟩ := (front p).surjective x
    have same : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i _)
    generalize ht : t 0 = b at same
    rw [same]
    cases b <;> simp [receive,send,apply_run,bytes_group]

theorem canonical (a : Shared.Address p) :
    address p (a,fun _ => false) = publicAddr p a := by
  cases a <;> simp only [address,Equiv.coe_fn_mk,send,apply_run,Bool.false_eq_true,
    ite_false,ite_true] <;> rfl

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.WidePort
