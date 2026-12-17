import SecurityProofs.Quantum.RewindSearch
import SecurityProofs.Quantum.RewindOccupancy

/-!
Two labels in one FrodoKEM rewind probe. The message tape is the *only*
tape scored by the GHS25 monitor. For each slot the prekey is the message
XOR a private uniform mask. This equivalence of probability laws concerns
the independently sampled challenge tape after the issuance comparison.

A public lane can supply a G₂ and an F label. In a simulated decapsulation
these labels are the private extraction result and the actual final input,
including a fallback. This module takes labels and reversible gates as
inputs. It does not compile the controller or prove agreement of the gates.
-/

namespace Frodo.Security.QuantumPuncture.Rewind.TwoMarks
open Finset
open scoped Classical
noncomputable section
variable {J D C M S I : Type} {n : ℕ}

/-- A self-inverse bytewise pad on the same vectors used for Frodo messages. -/
def xorBytes (m a : Vector UInt8 n) : Vector UInt8 n :=
  Vector.ofFn fun i => m[i.val] ^^^ a[i.val]

theorem xor_inv (m a : Vector UInt8 n) : xorBytes (xorBytes m a) a = m := by
  apply Vector.ext
  intro i h
  simp [xorBytes, UInt8.xor_assoc]

theorem xor_comm (m a : Vector UInt8 n) : xorBytes m a = xorBytes a m := by
  apply Vector.ext
  intro i h
  simp [xorBytes, UInt8.xor_comm]

def pad (a : Vector UInt8 n) : Equiv.Perm (Vector UInt8 n) where
  toFun m := xorBytes m a
  invFun m := xorBytes m a
  left_inv m := xor_inv m a
  right_inv m := xor_inv m a

/-- Conditional on *any* fixed message vector, replacing uniform masks
by the corresponding prekeys preserves the entire sum of any score. -/
theorem pad_sum [Fintype J] [Fintype (Vector UInt8 n)]
    (m : J → Vector UInt8 n) (score : (J → Vector UInt8 n) → ℝ) :
    (∑ a : J → Vector UInt8 n, score (fun j => pad (a j) (m j))) = ∑ k, score k := by
  let e : Equiv.Perm (J → Vector UInt8 n) := Equiv.piCongrRight fun j => pad (m j)
  refine Eq.trans ?_ (Equiv.sum_comp e score)
  apply sum_congr rfl
  intro a _
  apply congrArg score
  funext j
  exact xor_comm (m j) (a j)

variable [Fintype J]

/-- Slot candidates for one label. The first field is a digest or a
ciphertext body, the second a salt and the third a message or prekey. -/
def matchesAt (label : J → D) (salt : J → S) (code : J → Equiv.Perm M) :
    Option (D × S × M) → Finset (J × M)
  | none => ∅
  | some (d,s,z) => (fiber label salt (d,s)).image fun j => (j, (code j).symm z)

theorem one_bound (label : J → D) (salt : J → S) (code : J → Equiv.Perm M)
    (v : Option (D × S × M)) :
    (matchesAt label salt code v).card ≤ occupancy (fun _ : J => ()) salt := by
  rcases v with _|⟨d,s,z⟩
  · simp [matchesAt]
  · have sub : fiber label salt (d,s) ⊆ fiber (fun _ : J => ()) salt ((),s) := by
      intro j hj
      exact mem_fiber.mpr (Prod.ext rfl (Prod.mk.inj (mem_fiber.mp hj)).2)
    exact card_image_le.trans ((card_le_card sub).trans (fiber_le_occupancy _ _ _))

theorem one_iff (label : J → D) (salt : J → S) (code : J → Equiv.Perm M)
    (v : Option (D × S × M)) (m : J → M) :
    (∃ x ∈ matchesAt label salt code v, m x.1 = x.2) ↔
      ∃ j, v = some (label j,salt j,code j (m j)) := by
  rcases v with _|⟨d,s,z⟩
  · simp [matchesAt]
  · constructor
    · rintro ⟨x,hx,hm⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hd,hs⟩ := Prod.mk.inj (mem_fiber.mp hj)
      exact ⟨j,congrArg some (Prod.ext hd.symm
        (Prod.ext hs.symm ((code j).eq_symm_apply.mp hm).symm))⟩
    · rintro ⟨j,hj⟩
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hj) |>.imp_right Prod.mk.inj
      exact ⟨_,mem_image.mpr ⟨j,mem_fiber.mpr rfl,rfl⟩, ((code j).symm_apply_apply _).symm⟩

/-- Derivation addresses use the Frodo order (digest, message, salt).
Final addresses use (ciphertext body, salt, suffix). -/
structure Labels (D M S C : Type) where
  derive : Option (D × M × S)
  final : Option (C × S × M)

def flip (v : D × M × S) : D × S × M := (v.1,v.2.2,v.2.1)

def candidates (digest : J → D) (body : J → C) (salt : J → S) (code : J → Equiv.Perm M)
    (l : Labels D M S C) :=
  matchesAt digest salt (fun _ => Equiv.refl M) (l.derive.map flip) ∪
    matchesAt body salt code l.final

theorem two_bound (digest : J → D) (body : J → C) (salt : J → S) (code : J → Equiv.Perm M)
    (l : Labels D M S C) :
    (candidates digest body salt code l).card ≤ 2 * occupancy (fun _ : J => ()) salt := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (one_bound ..) (one_bound ..))

variable [Fintype I]

/-- One simultaneous probe at the prepared basis input. -/
def probe (digest : J → D) (body : J → C) (salt : J → S) (code : J → Equiv.Perm M)
    (labels : I → Labels D M S C) (before after : Unitary I) : Probe I J M where
  prepare := before
  reference := after
  candidates i := candidates digest body salt code (labels i)
  cost := 2 * occupancy (fun _ : J => ()) salt
  bound _ := two_bound _ _ _ _ _

/-- The probe marks exactly the union of the two address matches.
The F test also applies when the suffix is a different user's fallback. -/
theorem marked_iff (digest : J → D) (body : J → C) (salt : J → S)
    (code : J → Equiv.Perm M) (labels : I → Labels D M S C)
    (before after : Unitary I) (m : J → M) (i : I) :
    i ∈ ((probe digest body salt code labels before after).layer m).marked ↔
      (∃ j, (labels i).derive = some (digest j,m j,salt j)) ∨
      (∃ j, (labels i).final = some (body j,salt j,code j (m j))) := by
  simp only [Probe.layer,probe,mem_filter,mem_univ,true_and,candidates,mem_union,
    or_and_right,exists_or,one_iff]
  apply or_congr_left
  apply exists_congr
  intro j
  cases (labels i).derive with
  | none => simp
  | some v =>
    rcases v with ⟨d,z,s⟩
    simp [flip,and_comm]

/-- A list of padded rounds supplied by a reversible controller. -/
structure Round (I D M S C : Type) [Fintype I] where
  labels : I → Labels D M S C
  prepare : Unitary I
  reference : Unitary I

def probes (digest : J → D) (body : J → C) (salt : J → S) (code : J → Equiv.Perm M)
    (rs : List (Round I D M S C)) : List (Probe I J M) :=
  rs.map fun r => probe digest body salt code r.labels r.prepare r.reference

theorem budget_eq (digest : J → D) (body : J → C) (salt : J → S) (code : J → Equiv.Perm M)
    (rs : List (Round I D M S C)) :
    budget (probes digest body salt code rs) = rs.length * (2 * occupancy (fun _ : J => ()) salt) := by
  induction rs with
  | nil => simp [budget,probes]
  | cons r rs ih =>
    change 2 * occupancy (fun _ : J => ()) salt + budget (probes digest body salt code rs) = _
    rw [ih,List.length_cons]
    ring

/-- The supplied reference rounds may depend on the ciphertexts, salts and
independent pads. The test tape m is resampled *after* the rounds are fixed.
The GHS25 theorem covers the forward, phase and reverse computation. -/
theorem dummy_le [Fintype M] [Nonempty M] (digest : J → D) (body : J → C)
    (salt : J → S) (code : J → Equiv.Perm M) (rs : List (Round I D M S C))
    (E : Finset I) (x : State I) (unit : ‖x‖ = 1) :
    (∑ m : J → M, find (monitorLayers
      ((probes digest body salt code rs).map (Probe.layer m)) E) x) / Fintype.card (J → M) ≤
      16 * (rs.length : ℝ) * occupancy (fun _ : J => ()) salt / Fintype.card M := by
  apply (independent _ E x unit).trans_eq
  rw [budget_eq]
  push_cast
  ring

end
end Frodo.Security.QuantumPuncture.Rewind.TwoMarks
