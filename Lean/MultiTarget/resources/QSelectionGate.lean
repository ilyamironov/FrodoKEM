import QSelected

/-! The selected-row XOR as a unitary on bounded sparse registers.
The key bank, digest bank, user and ciphertext are coherent controls.
Only the proof of the reference action uses the decoded table. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.QSelected
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 9500
set_option pp.maxSteps 450
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c a n : ℕ} [NeZero u] [LinearOrder (Derive p)]

abbrev Live (p : Profile) [LinearOrder (Derive p)] (n : ℕ) :=
  {r : QuantumSparseStorage.Register (Derive p) (Seed p) // r.val.length ≤ n+2}

abbrev Label (p : Profile) [LinearOrder (Derive p)] (u n a : ℕ) :=
  (Fin u → Pub p) × (Fin u → Field p) × Fin u × Body p × Salt p × Live p n × (Val a → Bool)

variable (base : Ietf.Primitives) (T : Table p) (cx : Address (Derive p) a) (q : ℕ)

/-- Direct action on a list of at most n+2 rows. -/
def action : Label p u n a → Label p u n a
  | (keys,f,i,ct,s,r,dst) =>
    (keys,f,i,ct,s,r,(run base T keys f (Owner.hot i) ct s cx q n r.val.val dst).answer)

private theorem roundtrip (r : Live p n) : encode (decode r.val) = r.val :=
  decode_injective (decode_encode _)

theorem action_inv : Function.Involutive (action (u:=u) (n:=n) base T cx q) := by
  rintro ⟨keys,f,i,ct,s,r,dst⟩
  let pk := keys (Wire.digestOwner p f (f i))
  let enc := fun x => (pke p (primitives p base T)).encrypt (keys (Wire.digestOwner p f x))
  let V : Transport.View u 0 (Field p) (Field p) (Salt p) (Seed p) (Body p) :=
    ⟨f,enc,fun _ => s,fun _ => ct,⟨fun _ => f i,fun _ => f i,f⟩,
      fun _ => Equiv.refl _,fun _ => f i⟩
  have cap : (encode (decode r.val)).val.length ≤ n+2 := by rw [roundtrip]; exact r.property
  have h := QExtract.first_inv base T pk V i ct s (fun _ _ => rfl) cx q n (decode r.val) cap dst
  rw [roundtrip] at h
  simp only [action,run_eq,Prod.mk.injEq,true_and]
  exact h

def permutation (u n : ℕ) [NeZero u] : Equiv.Perm (Label p u n a) :=
  (action_inv (u:=u) (n:=n) base T cx q).toPerm _

def gate (u n : ℕ) [NeZero u] : Unitary (Label p u n a) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (permutation base T cx q u n)

variable (keys : Fin u → Pub p) (g : G₁ p)
    (fb : Fin u → Field p) (salt : GHS5.Slot u c → Salt p)
    (aux : Shared.Coins p u c) (body : GHS5.Slot u c → Body p)
    (i : Fin u) (ct : Body p) (s : Salt p) (r : Live p n) (dst : Val a → Bool)

def reference : Label p u n a :=
  let V := view base T keys g fb salt aux body
  (keys,g ∘ keys,i,ct,s,r,fun j =>
    dst j ^^ value cx.encode (Transport.select V i ct s ((),decode r.val)) j)

theorem action_eq :
    action base T cx q (keys,g ∘ keys,i,ct,s,r,dst) =
      reference base T cx keys g fb salt aux body i ct s r dst := by
  have cap : (encode (decode r.val)).val.length ≤ n+2 := by rw [roundtrip]; exact r.property
  have h := first base T keys g fb salt aux body i ct s cx q () n (decode r.val) cap dst
  rw [roundtrip] at h
  simp only [action,h,reference]

theorem basis (z : ℂ) :
    gate base T cx q u n (EuclideanSpace.single (keys,g ∘ keys,i,ct,s,r,dst) z) =
      EuclideanSpace.single (reference base T cx keys g fb salt aux body i ct s r dst) z := by
  rw [gate,EuclideanSpace.piLpCongrLeft_single]
  exact congrArg (fun l => EuclideanSpace.single l z)
    (action_eq base T cx q keys g fb salt aux body i ct s r dst)

theorem amplitudes (ψ : State (Label p u n a)) :
    gate base T cx q u n ψ (keys,g ∘ keys,i,ct,s,r,dst) =
      ψ (reference base T cx keys g fb salt aux body i ct s r dst) :=
  congrArg ψ (action_eq base T cx q keys g fb salt aux body i ct s r dst)

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic.QSelected
