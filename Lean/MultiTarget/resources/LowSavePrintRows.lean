import LowSavePrintPins
import LowSavePlace

/-! Print each guarded reply record directly on the original register.
Both the symbolic row and the emitted row are empty outside the clock. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (missing)
open Mark.Route Mark.Route.Flat
open private Mark.Route.Flat.number from FlatControl
open PublicGen (ofFamily Expr)
open BitRecord (span Format replyFormat)
open Structural.Control (compileAll)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth

local notation "fld" => Routed.Joint.Switch.Focus.fields
variable {p : Profile} {n m b l : ℕ}

private def directRow (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (i : ℕ) : List (Local (Header p) (n+1)) :=
  if h : i < l then (Route.Flat.cell p f (⟨i,h⟩ : Fin l)).map (Placement.wire (u.board.wires ⟨i,h⟩))
  else []

private theorem direct_fields (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (i : ℕ) :
    ((compileAll (compileAll (rowAt p f l i))).map fld).map (relocate (Save.numberAt u i)) =
      (directRow p f u i).map fld := by
  by_cases h : i < l
  · simp only [rowAt,directRow,dite_eq_left h,Route.Flat.cell]
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro g _
    exact (relocate_wire (u.board.wires ⟨i,h⟩) (Save.numberAt u i)
      (Save.wire_eq u ⟨i,h⟩) g).symm
  · rw [rowAt,directRow,dite_eq_right h,dite_eq_right h]
    rfl

private theorem direct_one (p : Profile) (f : Format m b) (u : Place (n+1) m b l)
    (i : Fin l) :
    ((directRow p f u i.val).map Op.localGate).map AddressWire.Instr.legacy =
      Route.Flat.one u.board p f i := by
  simp only [directRow,dite_eq_left i.isLt,Fin.eta,Route.Flat.one,Placement.lift,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] {d : ℕ}

local notation "In" => packetInput p users caps true
local notation "B" => fun j => Physical.entryWidth p (widths j)
local notation "A" => 8*p.secBytes
local notation "L" => fun j => 2*a.uniform.time j
local notation "fmt" => fun j => replyFormat p (widths j)
local notation "place₀" => Save.place a sz

private def spanCount : Counter In d (fun j _ _ => span A (B j) (L j)) :=
  let e := PublicGen.Expr.entry
  Mark.Route.Flat.number a sz (Expr.out + ((2*Expr.q)*e + (1+(3*(4*e+3)+2))))

private def directPins {i : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d i) :
    WireMap In d (fun j x r => Save.numberAt (place₀ j) (i j x r)) :=
  let base := Mark.Route.Flat.number a sz (d:=d) (Routing.right p)
  let dest := Mark.Route.Flat.number a sz (d:=d)
    (Detector.offsetExpr p + (Expr.port + ((Expr.seed + (Expr.w+1))+1)))
  Save.physicalMap (Counter.const A) (spanCount a sz) dest
    (Mark.Route.Flat.number a sz (Routing.history p)) base (Counter.const (portWidth p)) idx

def rowScript {i : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d i)
    (body : Indexed In d (missing p) (fun j x r =>
      if h : i j x r < L j then
        (record (Header p) (fmt j) (⟨i j x r,h⟩ : Fin (L j))).map
          (Routed.Joint.Switch.Focus.fields (w:=shortSpan A (B j) (L j)))
      else [])) :
    Script In d (fun j x r =>
      if h : i j x r < L j then AddressWire.Binary.encode
        (Route.Flat.one (place₀ j).board p (fmt j) ⟨i j x r,h⟩)
      else []) := by
  have body' : Indexed In d (missing p) (fun j x r => (rowAt p (fmt j) (L j) (i j x r)).map fld) := by
    apply body.congr
    intro j x r _
    unfold rowAt
    split <;> rfl
  let g := fun j x r => directRow p (fmt j) (place₀ j) (i j x r)
  have raw := controlledReader (p:=p) (w:=fun j => shortSpan A (B j) (L j))
    (g:=fun j x r => rowAt p (fmt j) (L j) (i j x r)) (spanCount a sz) body'
  have sc : Indexed In d (missing p) (fun j x r => (g j x r).map fld) := by
    apply (relocateReader (wire:=fun j x r => Save.numberAt (place₀ j) (i j x r))
      raw (directPins a sz idx)).congr
    intro j x r _
    exact direct_fields p (fmt j) (place₀ j) (i j x r)
  refine (printLocals (w:=placeWidth a sz) (g:=g) sc).congr ?_
  intro j x r _
  split
  · rename_i h
    exact congrArg (AddressWire.Binary.encode (w:=placeWidth a sz j))
      (direct_one p (fmt j) (place₀ j) ⟨i j x r,h⟩)
  · rename_i h
    simp only [g,directRow,dite_eq_right h]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
