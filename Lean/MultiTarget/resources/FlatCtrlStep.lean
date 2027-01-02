import FlatCtrlMap
import FlatCode

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (missing rule)
local notation "fields₀" => Routed.Joint.Switch.Focus.fields
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open BitRecord (span Format)
open SelectWrite (Place)
open Structural.Control (compileAll)

variable {p : Profile} {n m b l : ℕ}

/-- Peel off the final scratch wire so indexed gates have a nonempty
    ambient space even for an empty history. -/
abbrev shortSpan (m b l : ℕ) := m + (l*b + (1+(3*BitRecord.budget b+1)))

def rowAt (p : Profile) (f : Format m b) (l i : ℕ) :
    List (Local (Header p) (shortSpan m b l+1)) :=
  if h : i < l then record (Header p) f (⟨i,h⟩ : Fin l) else []

def localRow (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (prefix₀ pool₀ i : ℕ) : List (Local (Header p) (prefix₀+pool₀+n+1)) :=
  if h : i < l then
    let w := (u.board.wires ⟨i,h⟩).trans (shift prefix₀ pool₀ n)
    (cell p f (⟨i,h⟩ : Fin l)).map (Placement.wire w)
  else []

def numberAt (u : Place n m b l) (off i : ℕ) :=
  physicalPin off m (span m b l) u.dest u.rows u.payload u.temp i

theorem localRow_fields (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (prefix₀ pool₀ i : ℕ) :
    ((compileAll (compileAll (rowAt p f l i))).map fields₀).map
      (relocate (numberAt u (prefix₀+pool₀) i)) =
      (localRow p f u prefix₀ pool₀ i).map fields₀ := by
  by_cases h : i < l
  · simp only [rowAt,localRow,dite_eq_left h,cell]
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro g _
    exact (relocate_wire ((u.board.wires ⟨i,h⟩).trans (shift prefix₀ pool₀ n))
      (numberAt u (prefix₀+pool₀) i) (physicalPin_eq u (prefix₀+pool₀) ⟨i,h⟩) g).symm
  · rw [rowAt,localRow,dite_eq_right h,dite_eq_right h]
    rfl

theorem localRow_one (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (prefix₀ pool₀ : ℕ) (i : Fin l) :
    ((localRow p f u prefix₀ pool₀ i.val).map Op.localGate).map AddressWire.Instr.legacy =
      AddressWire.Install.code (shift prefix₀ pool₀ n) (one u.board p f i) := by
  simp only [localRow,dite_eq_left i.isLt,Fin.eta,AddressWire.Install.code,one,
    Placement.lift,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

/-- Each row printer first reads the unguarded record, compiles both
    controls and renumbers all operands into the common register. -/
def rowPrint {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}
    {n m b l prefix₀ pool₀ : ℕ → ℕ}
    {p : Profile} {f : ∀ j, Format (m j) (b j)}
    {u : ∀ j, Place (n j+1) (m j) (b j) (l j)} {i : ∀ j, X j → List ℕ → ℕ}
    (size : Counter input d (fun j _ _ => span (m j) (b j) (l j)))
    (pos : WireMap input d (fun j x r => numberAt (u j) (prefix₀ j+pool₀ j) (i j x r)))
    (body : Indexed input d (missing p) (fun j x r =>
      (rowAt p (f j) (l j) (i j x r)).map fields₀)) :
    Script input d (fun j x r => AddressWire.Binary.encode
      (((localRow p (f j) (u j) (prefix₀ j) (pool₀ j) (i j x r)).map Op.localGate).map
        AddressWire.Instr.legacy)) := by
  refine printLocals (w:=fun j => prefix₀ j+pool₀ j+n j)
    (g:=fun j x r => localRow p (f j) (u j) (prefix₀ j) (pool₀ j) (i j x r)) ?_
  have raw := controlledReader (p:=p) (w:=fun j => shortSpan (m j) (b j) (l j))
    (g:=fun j x r => rowAt p (f j) (l j) (i j x r)) size body
  apply (relocateReader (wire:=fun j x r =>
    numberAt (u j) (prefix₀ j+pool₀ j) (i j x r)) raw (@pos)).congr
  intro j x r _
  exact localRow_fields p (f j) (u j) (prefix₀ j) (pool₀ j) (i j x r)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
