import StructControlBase
import StructControlGuard

/-! Route a family of source actions by the three coherent cursors.
The route is static. No cursor value is inspected by the compiler. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}

open Source Source.Adaptive Source.Adaptive.Compact
open Physical.HeaderGate


def pad (x : Core H n) := blank (blank (blank x))
def shift (i : Fin n) := atBit (atBit (atBit i))

@[simp] theorem pad_shift (x : Core H n) (i : Fin n) :
    (pad x).2 (shift i) = x.2 i := by simp [pad,blank,shift]

variable (d : Bank p w u k)
abbrev Row (w : ℕ) (α : Type) := Fin (w+1) → Fin (w+1) → Fin (w+1) → α
abbrev Cells (p : Profile) (w k : ℕ) := List (Local (Header p) (Translate.width p w+k))

def select (g : Row w (Cells p w k)) :=
  sweep (fun b => atBit (atBit (d.live (.live (.right b),false)))) fun b =>
    sweep (fun a => atBit (d.live (.live (.left a),false))) fun a =>
      sweep (fun i => d.live (.live (.target i),false)) fun i => g i a b

def stepCost (w n : ℕ) := (w+1) * (15*n+2)

theorem len_select {g : Row w (Cells p w k)} {l : ℕ} (h : ∀ i a b, (g i a b).length ≤ l) :
    (select d g).length ≤ stepCost w (stepCost w (stepCost w l)) :=
  len_sweep _ _ fun b => len_sweep _ _ fun a => len_sweep _ _ fun i => h i a b

theorem select_ok {r : Cursors p w u} {v : Bits k} (ready : Ready d r v)
    {g : Row w (Cells p w k)} {U : Row w (Unitary (Wires p w))}
    (h : ∀ i a b, Along (route v) (U i a b) (chain (g i a b))) :
    Along (pad ∘ route v) (U r.target r.left r.right) (chain (select d g)) := by
  have t (a b : Fin (w+1)) := sweep_ok (fun i => h i a b)
    (c:=fun i => d.live (.live (.target i),false)) (j:=r.target) (by
      intro i x; rw [ready.lookup]; simp [bits])
  have l (b : Fin (w+1)) := sweep_ok (fun a => t a b)
    (c:=fun a => atBit (d.live (.live (.left a),false))) (j:=r.left) (by
      intro a x; simp only [Function.comp_apply,blank,source,ready.lookup,Bool.xor_false]; rfl)
  exact sweep_ok l (c:=fun b => atBit (atBit (d.live (.live (.right b),false))))
    (j:=r.right) (by
      intro b x; simp only [Function.comp_apply,blank,source,ready.lookup,Bool.xor_false]; rfl)

def work : Opcode p → Row w (Option (Local (Frame p) (w+1)))
  | .x | .load _ => fun i _ _ => some (.x i)
  | .cx => fun i a _ => some (.cx a i)
  | .ccx => fun i a b => some (.ccx a b i)
  | .had => fun i _ _ => some (.had i)
  | .t => fun i _ _ => some (.t i)
  | .tdg => fun i _ _ => some (.tdg i)
  | .read v => fun i _ _ => some (.read v i)
  | .swap v t => fun i _ _ => some (.swap v t i)
  | _ => fun _ _ _ => none

def runWork : Option (Local (Frame p) (w+1)) → Unitary (Wires p w)
  | some g => localGate g
  | none => LinearIsometryEquiv.refl ℂ _

def cells (g : Option (Local (Frame p) (w+1))) : Cells p w k :=
  match g with
  | some l => base d.aux l
  | none => []

theorem cells_ok (h : PrivateCoins.Tape p) (T : Table p) {r : Cursors p w u} {v : Bits k}
    (ready : Ready d r v) (g : Option (Local (Frame p) (w+1))) :
    Along (route v) (runWork g) (chain (cells d g)) := by
  cases g with
  | none => exact fun _ _ h => h
  | some g => exact base_ok h T d.aux v ready.free g

theorem len_cells (g : Option (Local (Frame p) (w+1))) :
    (cells d g).length ≤ 17 * Translate.spill p + 15 := by
  cases g with
  | none => exact Nat.zero_le _
  | some g => exact len_base d.aux g

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
