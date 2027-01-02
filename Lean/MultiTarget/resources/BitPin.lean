import UniformPorts
import UniformLocal

/-! Wire selectors for the two XOR response registers. The decoder scans
the two response masks in order. Addresses and other header bits do not
affect its result. A mask with no set bit selects the tag of the shared reply. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

abbrev ReplyPin (p : Profile) := Fin (rowBits p) ⊕ Fin (p.secBytes*8)

namespace ReplyPin
variable {p : Profile} {w : ℕ}

def get (r : Header p) : ReplyPin p → Bool
  | .inl i => r.1.2 i
  | .inr i => r.2.2 i

def pins (p : Profile) : List (ReplyPin p) :=
  (List.finRange (rowBits p)).map Sum.inl ++ (List.finRange (p.secBytes*8)).map Sum.inr

theorem pins_length (p : Profile) : (pins p).length = rowBits p + p.secBytes*8 := by
  simp [pins]

def decode (r : Header p) : ReplyPin p :=
  ((pins p).find? (get r)).getD (.inl ⟨0, by unfold rowBits; omega⟩)

def mask (r : Header p) (j : ReplyPin p) : Header p :=
  ((r.1.1,fun i => decide (Sum.inl i = j)), r.2.1, fun i => decide (Sum.inr i = j))

theorem decode_mask (r : Header p) (j : ReplyPin p) : decode (mask r j) = j := by
  have on (l : ReplyPin p) : get (mask r j) l = decide (l = j) := by cases l <;> rfl
  unfold decode
  cases e : (pins p).find? (get (mask r j)) with
  | none =>
    have hj : j ∈ pins p := by cases j <;> simp [pins]
    exact (List.find?_eq_none.mp e j hj (by simp [on])).elim
  | some k =>
    have h := List.find?_some e
    rw [on] at h
    exact of_decide_eq_true h

def toggle (j : ReplyPin p) (r : Header p) : Header p :=
  match j with
  | .inl i => ((r.1.1,Local.flip i r.1.2),r.2)
  | .inr i => (r.1,r.2.1,Local.flip i r.2.2)

@[simp] theorem twice (j : ReplyPin p) (r : Header p) : toggle j (toggle j r) = r := by
  cases j <;> simp [toggle]

theorem other (j k : ReplyPin p) (r : Header p) (h : j ≠ k) : get (toggle k r) j = get r j := by
  cases j <;> cases k <;> simp_all [get,toggle,Local.flip,Function.update_of_ne]

/-- With no source pin this is a CNOT from the work wire. With a
distinct source pin it is a Toffoli. Repeated pins specify identity. -/
def fire (src : Option (ReplyPin p)) (dst : ReplyPin p) (r : Header p) (b : Bool) : Bool :=
  b && match src with
  | none => true
  | some j => decide (j ≠ dst) && get r j

def drive (src : Option (ReplyPin p)) (dst : ReplyPin p) (r : Header p) (b : Bool) :=
  if fire src dst r b then toggle dst r else r

@[simp] theorem drive_twice (src : Option (ReplyPin p)) (dst : ReplyPin p) (r : Header p) (b : Bool) :
    drive src dst (drive src dst r b) b = r := by
  have same : fire src dst (toggle dst r) b = fire src dst r b := by
    cases src with
    | none => rfl
    | some j =>
      by_cases h : j = dst
      · simp [h,fire]
      · simp [fire,other _ _ _ h]
  unfold drive
  cases e : fire src dst r b <;> simp [same,e]

def atWork (j : ReplyPin p) (i : Fin w) : Unitary (Register p w) :=
  Local.toggleGate i (fun x => get x.1 j) (fun _ _ => rfl)

def atPort (src : Option (ReplyPin p)) (dst : ReplyPin p) (i : Fin w) : Unitary (Register p w) :=
  let f : Register p w → Register p w := fun x => (drive src dst x.1 (x.2 i),x.2)
  have inv : Function.Involutive f := fun _ => Prod.ext (drive_twice _ _ _ _) rfl
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f inv inv)

end ReplyPin
end
end Frodo.Security.SeedOnly.UniformGate
