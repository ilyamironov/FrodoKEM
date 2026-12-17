import PublicProgram
import Selector.Budget
import SecurityProofs.GHSFrodo.Xor

/-!
A source instruction for a coherent read of the shared expansion oracle.
The tag, seed, answer and controls may be entangled with the rest of the
workspace. The two encodings can pad the different row lengths. Returning
the all-zero word on an inactive control leaves its answer unchanged.
-/
namespace Frodo.Security.SeedOnly.Wire
open Figure5Profile Figure5Expansion Figure5Matching Figure5MeasuredMulti
open Frodo.KEM (Profile)
open GHS25.Selector.Multiplex
open GHSFrodo.Reprogram (controlled controlled_local)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4800
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {I H : Type} [Fintype I] [Fintype H] {b : ℕ}

private def replyAt (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b)
    (T : Table p) : Seed p ⊕ Seed p → H → QROM.Word b
  | .inl s, h => key s h (T .key s)
  | .inr s, h => enc s h (T .enc s)

/-- Reinterpret the source workspace as an address, an XOR answer
register and untouched controls, then restore the register ordering. -/
def expansionXor (e : I ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b)
    (T : Table p) : Unitary I :=
  relabel e (controlled (fun _ h f => f h) (replyAt key enc T))

/-- Pointwise action on an arbitrary entangled state. The address and
control stay put, and the encoded row is XORed into the answer. -/
theorem expansionXor_apply (e : I ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b)
    (T : Table p) (ψ : State I) (a : Seed p ⊕ Seed p) (y : QROM.Word b) (h : H) :
    expansionXor e key enc T ψ (e.symm (a,y,h)) =
      ψ (e.symm (a, QROM.wordXor y
        (a.elim (fun s => key s h (T .key s)) (fun s => enc s h (T .enc s))), h)) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : L (expansionXor e key enc T ψ) =
      controlled (fun _ h f => f h) (replyAt key enc T) (L ψ) := by
    simp only [L, expansionXor, relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have atWord := congrArg (fun v : State (QROM.Basis (Seed p ⊕ Seed p) H b) => v (a,y,h)) eq
  cases a <;> exact atWord

/-- On an amplitude supported at one tagged address the answer depends
only on the genuine row for that address. Unused padding is never read. -/
theorem expansionXor_local (e : I ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b) :
    localAt (fun T : RawTable p => expansionXor e key enc (unpack p T))
      (fun i => (e i).1) := by
  intro T T' ψ agree
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  apply congrArg L.symm
  apply controlled_local
  intro a nz
  have hn : ψ (e.symm a) ≠ 0 := nz
  have same := agree (e.symm a) hn
  simp only [e.apply_symm_apply] at same
  funext h
  cases hx : a.1 with
  | inl s =>
    rw [hx] at same
    exact congrArg (fun v : Buffers p => key s h v.1) same
  | inr s =>
    rw [hx] at same
    exact congrArg (fun v : Buffers p => enc s h v.2) same

variable {W : Type} [Fintype W] {n u q : ℕ}

/-- One source call, including when its address is a superposition over
the two domains. Subsequent fixed-table restriction can only lower the cost. -/
theorem DirectReads.expansionXor
    (e : Parallel.Work p W n ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b)
    {t : RawTable p → Parallel.Program p W n u} (tail : DirectReads q t) :
    DirectReads (q+1) (fun T => .gate (expansionXor e key enc (unpack p T)) (t T)) :=
  DirectReads.query _ _ (expansionXor_local e key enc) tail

/-- A mixed-tag call still costs at most one key query if the surrounding
program is allowed to use the full encryption table freely. -/
theorem DirectReads.expansionXorAt
    (e : Parallel.Work p W n ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (key : Seed p → H → Row p .key → QROM.Word b)
    (enc : Seed p → H → Row p .enc → QROM.Word b) (D : Seed p → Buffers p)
    {t : (Seed p → Buffers p) → Parallel.Program p W n u} (tail : DirectReads q t) :
    DirectReads (q+1) (fun T => .gate
      (Wire.expansionXor e key enc (unpack p (Sum.elim T D))) (t T)) :=
  DirectReads.query _ _ (GHS25.Selector.Budget.local_restrict (expansionXor_local e key enc) D) tail

/-- With the encryption table fixed, an instruction acting trivially
on the key domain costs zero queries to the key table. -/
theorem DirectReads.encryptionOnly
    (e : Parallel.Work p W n ≃ QROM.Basis (Seed p ⊕ Seed p) H b)
    (enc : Seed p → H → Row p .enc → QROM.Word b)
    (D : Seed p → Buffers p)
    {t : (Seed p → Buffers p) → Parallel.Program p W n u} (tail : DirectReads q t) :
    DirectReads q (fun T => .gate
      (Wire.expansionXor e (fun _ _ _ _ => false) enc (unpack p (Sum.elim T D))) (t T)) := by
  let off : Seed p → H → Row p .key → QROM.Word b := fun _ _ _ _ => false
  have eq (T : Seed p → Buffers p) :
      replyAt off enc (unpack p (Sum.elim T D)) =
      replyAt off enc (unpack p (Sum.elim D D)) := by
    funext x h
    cases x <;> rfl
  change DirectReads q (fun T =>
    .gate (Wire.expansionXor e off enc (unpack p (Sum.elim T D))) (t T))
  simp only [Wire.expansionXor, eq]
  exact DirectReads.gate _ tail

end
end Frodo.Security.SeedOnly.Wire
