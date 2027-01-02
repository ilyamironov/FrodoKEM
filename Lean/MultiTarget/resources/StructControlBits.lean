import StructControlWire

/-! Append an enable bit and one temporary wire to a local register.
All control operations use the original gate alphabet. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open QuantumPuncture Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable {H : Type} {n : ℕ}

def pair (e t : Bool) : Bits 2 := fun j => if j = 0 then e else t
def tag (e t : Bool) (x : Core H n) := Suffix.append (pair e t) x
def en (n : ℕ) : Fin (n+2) := Fin.natAdd n 0
def tmp (n : ℕ) : Fin (n+2) := Fin.natAdd n 1
def atBit (i : Fin n) := Fin.castAdd 2 i

@[simp] theorem en_tmp : en n ≠ tmp n := by simp [en,tmp]
@[simp] theorem end_ne (i : Fin n) : en n ≠ atBit i := (Suffix.ne i 0).symm
@[simp] theorem tmp_ne (i : Fin n) : tmp n ≠ atBit i := (Suffix.ne i 1).symm
@[simp] theorem nend (i : Fin n) : atBit i ≠ en n := (end_ne _).symm
@[simp] theorem ntmp (i : Fin n) : atBit i ≠ tmp n := (tmp_ne _).symm
@[simp] theorem atBit_eq (i j : Fin n) : atBit i = atBit j ↔ i = j := by simp [atBit]

@[simp] theorem enable (x : Core H n) (e t : Bool) : (tag e t x).2 (en n) = e :=
  Suffix.high _ (pair e t) 0
@[simp] theorem scratch (x : Core H n) (e t : Bool) : (tag e t x).2 (tmp n) = t :=
  Suffix.high _ (pair e t) 1
@[simp] theorem source (x : Core H n) (e t : Bool) (i : Fin n) :
    (tag e t x).2 (atBit i) = x.2 i := Suffix.low _ _ i

def invert (i : Fin n) (x : Core H n) := (x.1,Local.flip i x.2)

@[simp] theorem invert_source (x : Core H n) (e t : Bool) (i : Fin n) :
    invert (atBit i) (tag e t x) = tag e t (invert i x) := by
  simp only [tag,atBit,Suffix.append,invert,Local.flip,Suffix.replace,Suffix.low]

@[simp] theorem invert_tmp (x : Core H n) (e t : Bool) :
    invert (tmp n) (tag e t x) = tag e (!t) x := by
  refine Prod.ext rfl ?_
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    change Local.flip _ _ (atBit i) = (tag e (!t) x).2 (atBit i)
    simp [Local.flip]
  · intro b
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl|rfl
    · change Local.flip _ _ (en n) = (tag e (!t) x).2 (en n)
      simp [Local.flip]
    · change Local.flip _ _ (tmp n) = (tag e (!t) x).2 (tmp n)
      simp [Local.flip]

variable [Fintype H]
theorem cx (i j : Fin n) (ne : i ≠ j) (s : State (Core H n)) (x : Core H n) :
    (Local.cx i j).run s x = s (if x.2 i then invert j x else x) := by
  rw [Local.run,dite_eq_left ne]
  rfl

theorem ccx (i j l : Fin n) (ne : i ≠ l ∧ j ≠ l ∧ i ≠ j) (s : State (Core H n)) (x : Core H n) :
    (Local.ccx i j l).run s x = s (if x.2 i && x.2 j then invert l x else x) := by
  rw [Local.run,dite_eq_left ne]
  rfl

theorem read (u : H) (i : Fin n) (s : State (Core H n)) (x : Core H n) :
    (Local.read u i).run s x = s (if x.1 = u then invert i x else x) := by
  change s (if decide (x.1 = u) then invert i x else x) = _
  simp

theorem phase (i : Fin n) (s : State (Core H n)) (x : Core H n) :
    (Local.t i).run s x = (if x.2 i then ζ else 1) * s x := by
  rw [Local.run]
  rw [←at_wire i x, sliced,phaseAt]
  have h := at_wire i x s
  cases eq : x.2 i <;> rw [eq] at h <;> simp [h]

theorem phaseInv (i : Fin n) (s : State (Core H n)) (x : Core H n) :
    (Local.tdg i).run s x = (if x.2 i then ζ⁻¹ else 1) * s x := by
  rw [Local.run]
  rw [←at_wire i x, sliced,phaseInvAt]
  have h := at_wire i x s
  cases eq : x.2 i <;> rw [eq] at h <;> simp [h]

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
