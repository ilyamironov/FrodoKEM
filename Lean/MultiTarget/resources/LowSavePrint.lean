import LowSavePrintRows
import LowSaveCode
import MonitorFive

/-! Static uniform generation of the save-reply block. The history
clock determines the exact number of emitted rows, including zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (missing)
open Mark.Route.Flat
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

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] {d : ℕ}

local notation "In" => packetInput p users caps true
local notation "B" => fun j => Physical.entryWidth p (widths j)
local notation "A" => 8*p.secBytes
local notation "L" => fun j => 2*a.uniform.time j
local notation "fmt" => fun j => replyFormat p (widths j)
local notation "place₀" => Save.place a sz

private def directLoop
    (body : Indexed In (d+2) (missing p) (fun j _ r =>
      if h : atReg 1 r < L j then
        (record (Header p) (fmt j) (⟨atReg 1 r,h⟩ : Fin (L j))).map
          (Routed.Joint.Switch.Focus.fields (w:=shortSpan A (B j) (L j)))
      else [])) :
    Script In d (fun j _ _ => AddressWire.Binary.encode (Save.code a sz j)) := by
  let c : Counter In d (fun j _ _ => L j) := Mark.Route.Flat.number a sz (2*Expr.q)
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let step := rowScript a sz (i:=fun _ _ r => atReg 1 r) idx body
  refine (Script.each c (g:=fun j _ _ k =>
    if h : k < L j then AddressWire.Binary.encode (Route.Flat.one (place₀ j).board p (fmt j) ⟨k,h⟩)
    else []) step (by intros; rfl)).congr ?_
  intro j x r _
  simp only [dite_eq_left (Fin.isLt _),Fin.eta,Save.code,Route.Flat.program,
    AddressWire.Binary.encode,List.flatMap_assoc]
  rw [List.flatMap_def,List.finRange,List.map_ofFn]
  rfl

def script : Script In d (fun j _ _ => AddressWire.Binary.encode (Save.code a sz j)) :=
  let bits := Mark.Route.Flat.number a sz (d:=d+2) PublicGen.Expr.entry
  let count := Mark.Route.Flat.number a sz (d:=d+2) (2*PublicGen.Expr.q)
  let row := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let bit := Counter.reg (input:=In) (d:=d+2+2) ⟨1,by omega⟩
  let work := Mark.Route.Flat.number a sz (d:=d+2+2) PublicGen.Expr.w
  let val := replyReader p (w:=widths) work bit
  directLoop a sz (recordReader p (b:=B) (h:=L) (f:=fmt) bits count row val)

def engine : Engine a sz where
  code j _ := Save.code a sz j
  print := Save.script a sz

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
