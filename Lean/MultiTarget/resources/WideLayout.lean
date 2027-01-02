import PackedShadowBoot
import MatEmbed

/-! A clean embedding of an arbitrary register in work wires. The
header is blank between instructions. The high scratch bits are
restored after every comparison and exchange. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

abbrev extra (p : Profile) := portWidth p + 3
abbrev span (p : Profile) (n : ℕ) := (portWidth p+n) + (portWidth p+2)
def entry (p : Profile) : Header p ↪ Header p × Bits (portWidth p) :=
  ⟨fun h => ((initial p 0).1,portCode p h),fun _ _ e => (portCode p).injective (Prod.mk.inj e).2⟩
def zeros (p : Profile) : Bits (extra p) := fun _ => false
def scratch (p : Profile) : Scratch (portWidth p) (extra p) := Function.Embedding.refl _

def store (x : Register p n) : Register p (span p n+1) :=
  pack (k:=extra p) (a:=portWidth p) (n:=n) (zeros p) (entry p x.1) x.2

theorem binary_store (x : Register p n) :
    store x = Fetch.view p (portWidth p+n) (portWidth p+2)
      (binary p n x,initial p (extra p)) := by
  simp only [store,pack,packed,merge_eq]
  rfl

theorem injective : Function.Injective (store (p:=p) (n:=n)) := by
  intro x y h
  rw [binary_store,binary_store] at h
  exact (binary p n).injective (congrArg Prod.fst ((Fetch.view p _ _).injective h))

def pin (p : Profile) (n : ℕ) : Fin n ↪ Fin (span p n+1) :=
  ⟨work (n:=n) (portWidth p) (extra p),by intro i j h; simpa [work] using h⟩

theorem read (x : Register p n) (i : Fin n) : (store x).2 (pin p n i) = x.2 i :=
  work_val (portCode p x.1) x.2 (zeros p) i

theorem probe (x : Register p n) (i : Fin n) :
    store x ∈ probeBit p (pin p n i) ↔ x ∈ probeBit p i := by
  rw [probeBit_mem,probeBit_mem,read]

theorem replace (x : Register p n) (i : Fin n) (b : Bool) :
    ((store x).1,Function.update (store x).2 (pin p n i) b) =
      store (x.1,Function.update x.2 i b) := by
  have e := packed_put (portCode p x.1) x.2 (zeros p) i (x.2 i ^^ b)
  simp only [put,work_val,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at e
  exact Prod.ext rfl e

open private Source.Translate.wire_formula from UniformTranslate

theorem on_wire (i : Fin n) (U : Unitary Bool) :
    Along (store (p:=p)) (Local.onWire i U) (Local.onWire (pin p n i) U) := by
  intro s t eq x
  rw [Source.Translate.wire_formula,Source.Translate.wire_formula,read]
  apply congrArg (fun y => U y (x.2 i))
  ext b
  exact (congrArg (fun y => t y) (replace x i b)).trans (eq _)

theorem toggle (i : Fin n) (g : Register p n → Bool) (g' : Register p (span p n+1) → Bool)
    (h : ∀ y z, g (y,Local.flip i z) = g (y,z))
    (h' : ∀ y z, g' (y,Local.flip (pin p n i) z) = g' (y,z))
    (pred : ∀ x, g' (store x) = g x) :
    Along store (Local.toggleGate i g h) (Local.toggleGate (pin p n i) g' h') := by
  intro s t eq x
  change t (Local.toggle _ g' (store x)) = s (Local.toggle _ g x)
  rw [← eq]
  apply congrArg (fun y => t y)
  unfold Local.toggle
  rw [pred]
  split
  · simp only [Local.flip,read]
    exact replace x i _
  · rfl

end
end Frodo.Security.SeedOnly.UniformGate.Wide
