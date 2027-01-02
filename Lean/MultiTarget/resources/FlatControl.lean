import FlatCtrlStep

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

open QuantumSparseStorage.SlotGates (addressWidth)
open PublicGen (ofFamily Expr)
open BitRecord (selectionFormat)
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] {d : ℕ}

local notation "In" => packetInput p users caps true
local notation "B" => fun j => Physical.entryWidth p (widths j)
local notation "A" => 1+addressWidth p
local notation "L" => fun j => 2*a.uniform.time j
local notation "fmt" => fun j => selectionFormat (Classical.arbitrary (Field p)) (widths j)
local notation "place₀" => SelectWrite.place a sz
local notation "left₀" => fun j => dataBits p (users j)
local notation "poolSize" => fun j => pool p (users j)
attribute [local irreducible] placeWidth

private def number (e : Expr) : Counter In d (fun j _ _ => e.eval (ofFamily a sz) j) :=
  (Counter.unary (e.gen (ofFamily a sz)).generate 1).congr (by intros; rw [one_mul])

private def sizeCount : Counter In d (fun j _ _ => BitRecord.span A (B j) (L j)) :=
  let e := PublicGen.Expr.entry
  number a sz ((1+Expr.addr) + ((2*Expr.q)*e + (1+(3*(4*e+3)+2))))

def pinReader {i : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d i) :
    WireMap In d (fun j x r => numberAt (place₀ j) (offset p (users j)) (i j x r)) :=
  let base := number a sz (d:=d) (Routing.right p)
  let dest := base.sub (Counter.const A)
  physicalMap (offsetCount a sz) (Counter.const A) (sizeCount a sz) dest
    (number a sz (Routing.history p)) base (Counter.const (portWidth p)) idx

/-- The out-of-range clause is needed for a total reader when
    the clock vanishes. The loop only emits the in-range case. -/
def controlPrint {i : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d i)
    (body : Indexed In d (missing p) (fun j x r =>
      if h : i j x r < L j then
        (record (Header p) (fmt j) (⟨i j x r,h⟩ : Fin (L j))).map
          (Routed.Joint.Switch.Focus.fields (w:=shortSpan A (B j) (L j)))
      else [])) :
    Script In d (fun j x r =>
      if h : i j x r < L j then AddressWire.Binary.encode (Route.lift a sz j
        (one (place₀ j).board p (fmt j) ⟨i j x r,h⟩))
      else []) := by
  have body' : Indexed In d (missing p) (fun j x r => (rowAt p (fmt j) (L j) (i j x r)).map fields₀) := by
    apply body.congr
    intro j x r _
    unfold rowAt
    split <;> rfl
  refine (rowPrint (n:=placeWidth a sz) (m:=fun _ => A) (b:=B) (l:=L)
    (prefix₀:=left₀) (pool₀:=poolSize) (p:=p) (f:=fmt) (u:=place₀) (i:=i)
    (sizeCount a sz) (pinReader a sz idx) body').congr ?_
  intro j x r _
  split
  · rename_i h
    exact congrArg (AddressWire.Binary.encode (w:=width a sz j))
      (localRow_one p (fmt j) (place₀ j) (left₀ j) (poolSize j) ⟨i j x r,h⟩)
  · rename_i h
    rw [localRow,dite_eq_right h]
    rfl

/-- Print the ordered, doubly guarded history sweep directly on the
    padded common register. The depth parameter allows nesting. -/
def controlLoop
    (body : Indexed In (d+2) (missing p) (fun j _ r =>
      if h : atReg 1 r < L j then
        (record (Header p) (fmt j) (⟨atReg 1 r,h⟩ : Fin (L j))).map
          (Routed.Joint.Switch.Focus.fields (w:=shortSpan A (B j) (L j)))
      else [])) :
    Script In d (fun j _ _ => AddressWire.Binary.encode (write a sz j)) := by
  let c : Counter In d (fun j _ _ => L j) := number a sz (2*Expr.q)
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let step := controlPrint a sz (i:=fun _ _ r => atReg 1 r) idx body
  refine (Script.each c (g:=fun j _ _ k =>
    if h : k < L j then AddressWire.Binary.encode (Route.lift a sz j
      (one (place₀ j).board p (fmt j) ⟨k,h⟩))
    else []) step (by intros; rfl)).congr ?_
  intro j x r _
  simp only [dite_eq_left (Fin.isLt _),Fin.eta,write,Route.lift,orderedCode,program,
    AddressWire.Install.code,List.map_flatMap,AddressWire.Binary.encode,List.flatMap_assoc]
  rw [List.flatMap_def,List.finRange,List.map_ofFn]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
