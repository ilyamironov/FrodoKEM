import AddressWireInvoke
import StructPort
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

/-! Move the response from arbitrary selected work bits to the corresponding
reply pins and back. Each exchange is exactly three CNOTs. -/

structure Fits (v : Bits n → Bits w) (dst : Fin n ↪ Fin w) : Prop where
  target : ∀ y j, v y (dst j) = y j
  frame : ∀ y y' i, (∀ j, i ≠ dst j) → v y i = v y' i

variable {e : Header p ≃ D × Bits n} (f : Router e) (dst : Fin n ↪ Fin w)
    (v : Bits n → Bits w) (hv : Fits v dst)

include hv in
theorem flip (y : Bits n) (i : Fin n) : Local.flip (dst i) (v y) = v (Local.flip i y) := by
  funext j
  by_cases he : ∃ k, j = dst k
  · obtain ⟨k,rfl⟩ := he
    simp [Local.flip,hv.target,dst.injective.eq_iff,Function.update_apply]
  · rw [Local.flip,Function.update_of_ne (fun h => he ⟨i,h⟩)]
    exact hv.frame _ _ _ (fun k h => he ⟨k,h⟩)

def drive (j : Fin n) : Instr p w := .legacy (.drive none (f.pin j) (dst j))
def tap (j : Fin n) : Instr p w := .legacy (.tap (f.pin j) (dst j))
def swap (j : Fin n) := [drive f dst j,tap f dst j,drive f dst j]

variable (d : D) (h : Tape p) (T : Table p) (ψ : State (Space p w)) (z : Bus p)

theorem tap_at (x y : Bits n) (j : Fin n) (hv' : Fits v dst) :
    gate h T (tap f dst j).lower ψ (z,e.symm (d,x),v y) =
      ψ (z,e.symm (d,x),v (flipAt j (x j) y)) := by
  change ψ (z,Local.toggle (dst j) (fun r => ReplyPin.get r.1 (f.pin j)) (e.symm (d,x),v y)) = _
  simp only [Local.toggle,f.read,flipAt]
  cases x j <;> simp [flip dst v hv']

theorem drive_at (x y : Bits n) (j : Fin n) (hv' : Fits v dst) :
    gate h T (drive f dst j).lower ψ (z,e.symm (d,x),v y) =
      ψ (z,e.symm (d,flipAt j (y j) x),v y) := by
  change ψ (z,ReplyPin.drive none (f.pin j) (e.symm (d,x)) (v y (dst j)),v y) = _
  simp only [ReplyPin.drive,ReplyPin.fire,Bool.and_true,hv'.target,flipAt,f.flip]
  cases y j <;> rfl

theorem flip_eq (x : Bits n) (i : Fin n) (b : Bool) :
    flipAt i b x = Function.update x i (x i ^^ b) := by
  cases b <;> simp [flipAt, Local.flip]

include hv in
theorem swap_at (x y : Bits n) (j : Fin n) :
    gate h T (run (swap f dst j)) ψ (z,e.symm (d,x),v y) =
      ψ (z,e.symm (d,Function.update x j (y j)),v (Function.update y j (x j))) := by
  change gate h T (drive f dst j).lower (gate h T (tap f dst j).lower
    (gate h T (drive f dst j).lower ψ)) _ = _
  rw [drive_at f dst v d h T _ z _ _ _ hv,tap_at f dst v d h T _ z _ _ _ hv,
      drive_at f dst v d h T _ z _ _ _ hv]
  simp only [flip_eq,Function.update_self,Function.update_idem]
  cases x j <;> cases y j <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
