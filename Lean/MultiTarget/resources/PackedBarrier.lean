import PackedSupportTest

/-! # A lower bound for the current adaptive interface

A first transform already forces an exponential number of private address
literals in the first detector. This concerns the *universal* input columns
in LocalChecks.read. The columns use no occupied database rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressSupport
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open Rewind PrivateCoins Assembly RewindAmplify MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

open Source Adaptive Readout QuantumChallengeCell QuantumSparseStorage.SlotGates
open Simulation Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit Routed
variable {n q k : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))
variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap] (z : Packet p (users l) cap)
    (T : Table p) (k : ℕ)
    (gs : Routed.Ops p (BitSparse.width p (work l) (a.uniform.time l) k))

/-- Only the first probe, constant tapes, and inputs having empty history
and empty database. The output garbage is unconstrained. -/
def FirstCorrect : Prop := ∀ d : Field p,
  let r := Joint.programs a l cap z (constant d) T
  ∀ b : Key p, ∀ y, prepared (Assembly.gate (constant d) T (block gs))
      ((BitSparse.frame cx (work l) (a.uniform.time l) k r.fits).label
        (column (work l) r.height b)) y ≠ 0 →
    (y.2 (Fin.last _) = true ↔
      Control.Structural.test z.1.candidate r.tree r.height (some 0) (column (work l) r.height b))

theorem distinguish (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (ok : FirstCorrect cx a l cap z T k gs) (j : Readout.Slot (users l) cap) :
    let e := probeKey (z.1.candidate j) (z.1.salt j)
    ∀ v b, e v ∉ support gs → e b ∉ support gs → v = b := by
  intro e v b hv hb
  let σ := Equiv.swap (e v) (e b)
  have fix : ∀ x ∈ support gs, σ x = x := by
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hx)) (fun h => hb (h ▸ hx))
  let r := Joint.programs a l cap z (constant v) T
  let X := fun t => (BitSparse.frame cx (work l) (a.uniform.time l) k r.fits).label
    (column (work l) r.height (e t))
  have move : rename σ _ (X v) = X b := by
    unfold X
    rw [← column_rename,show σ (e v) = e b from Equiv.swap_apply_left _ _]
  have valid (t : Field p) (y) (hy : prepared (Assembly.gate (constant v) T (block gs))
      (X t) y ≠ 0) : y.2 (Fin.last _) = true ↔ t = v := by
    exact (ok v (e t) y hy).trans (one_test a l cap z T suffix head nonzero j t v _)
  have eq := sameFlag (constant v) T gs fix (fun _ => rfl) (X v) (Fin.last _)
    (valid v) (Q:=b = v) (by rw [move]; exact valid b)
  exact (eq.mp rfl).symm

theorem field_card (p : Profile) : Fintype.card (Field p) = 2^(8*p.secBytes) := by
  rw [Fintype.card_congr (BitRecord.Reply.bitsOf p)]
  simp [BitRecord.Reply.Buf,BitRecord.Reply.width,Bits,Nat.mul_comm]

theorem support_floor (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (ok : FirstCorrect cx a l cap z T k gs) :
    2^(8*p.secBytes) ≤ (support gs).length + 1 := by
  rw [← field_card]
  let j : Readout.Slot (users l) cap := (0,0)
  exact separating gs (probeKey (z.1.candidate j) (z.1.salt j))
    (distinguish cx a l cap z T k gs suffix head nonzero ok j)

theorem detector_floor (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (ok : FirstCorrect cx a l cap z T k gs) (d : ℕ) :
    2^(8*p.secBytes) ≤ 2*gs.length + 1 ∧
    (2^(8*p.secBytes)-1)*(6*portWidth p+2)+1 ≤ blockPhysical d gs := by
  have n := support_floor cx a l cap z T k gs suffix head nonzero ok
  exact ⟨n.trans (Nat.add_le_add_right (length_le gs) _),
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr n)) _).trans
      (primitive_charge gs d)⟩

theorem local_floor (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (g : BitSparse.Code p (work l) (a.uniform.time l) k)
    (ok : ∀ h, BitSparse.LocalChecks cx (Joint.programs a l cap z h T) z.1.candidate h T g)
    (d : ℕ) :
    2^(8*p.secBytes) ≤ 2*(g.read (some 0)).length + 1 ∧
    (2^(8*p.secBytes)-1)*(6*portWidth p+2)+1 ≤ blockPhysical d (g.read (some 0)) := by
  refine detector_floor cx a l cap z T k _ suffix head nonzero ?_ d
  have bound := output_le a l z.1.keys
  rw [head,List.length_cons] at bound
  intro x r b y hy
  exact (ok (constant x)).read (some ⟨0,by omega⟩) (column _ _ b)
    (by rw [empty]; exact Nat.zero_le _) y hy

end
end Frodo.Security.SeedOnly.UniformGate.AddressSupport
