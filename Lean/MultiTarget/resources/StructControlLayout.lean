import StructControlBase

/-! A concrete socket bank. The suffix can keep arbitrary spectator
bits for surrounding blocks, including joint superpositions. -/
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


abbrev bankWidth (p : Profile) (w u s : ℕ) := Translate.spill p + 3 + (span p w u + s)

def standard (p : Profile) (w u s : ℕ) : Bank p w u (bankWidth p w u s) where
  pin := ⟨fun q => Fin.natAdd (Translate.spill p + 3) (Fin.castAdd s (socketIndex p w u q)),
    by intro i j e; apply (socketIndex p w u).injective; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val e)⟩
  aux := ⟨Fin.castAdd (span p w u+s),by intro i j e; have he := congrArg Fin.val e; exact Fin.ext he⟩

def contents (r : Cursors p w u) (y : Reply p) (z : Bits n) :
    Bits (bankWidth p w u n) :=
  concat (fun _ => false, concat (fun i => inputs (bits r) y ((socketIndex p w u).symm i), z))

theorem contents_pin (r : Cursors p w u) (y : Reply p) (z : Bits n) (q : Socket p w u) :
    contents r y z ((standard p w u n).pin q) = inputs (bits r) y q := by
  change contents r y z (Fin.natAdd (Translate.spill p+3) (Fin.castAdd n (socketIndex p w u q))) = _
  rw [contents,Suffix.high,Suffix.low,Equiv.symm_apply_apply]

theorem standard_ready (r : Cursors p w u) (y : Reply p) (z : Bits n) :
    Ready (standard p w u n) r (contents r y z) where
  free := by
    intro i
    change contents r y z (Fin.castAdd (span p w u+n) i) = false
    rw [contents,Suffix.low]
  drives := fun i b => contents_pin r y z (.live i,b)
  high := contents_pin r y z (.zero,true)

theorem bank_poly (p : Profile) {w u s : ℕ → ℕ} (hw : Poly w) (hu : Poly u) (hs : Poly s) :
    Poly fun i => bankWidth p (w i) (u i) (s i) := by
  have c := ((((((Poly.const 3).mul (hw.add (Poly.const 1))).add hu).add
    (Poly.const (replyWidth p))).add (Poly.const 1)).add (Poly.const (latchWidth p)))
  exact (Poly.const (Translate.spill p + 3)).add
    ((((c.add (Poly.const (replyWidth p + 2))).mul (Poly.const 2))).add hs)

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
