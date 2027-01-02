import RoutePrintPin
import RouteOrderPrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (missing plan formulaGates index0 safe)
open Formula (Scanned)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "G" => formulaGates p
local notation "zero₀" => missing p
local notation "D" => placeWidth a sz
local notation "size₀" => width a sz
local notation "B" => fun j => dataBits p (users j)
local notation "K" => fun j => pool p (users j)
local notation "O" => fun j => offset p (users j)
attribute [local irreducible] placeWidth

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

open AddressWire.Binary (encode_append)

/-- The loop index selects the destination operand in the clean bank. -/
def loadPrint : Script In d (fun j z r => AddressWire.Binary.encode (load a sz j z (i j z r))) :=
  orderPrint (p:=p) (w:=size₀) (U:=users)
    (xs:=fun j z r => pinCode a sz j z (i j z r)) (usersCount a sz)
    (pinPrint a sz (i:=fun j z r => i j z (r.drop 2)) (slot.weakenBy 2)
      (Counter.reg (d:=d+2) ⟨1,by omega⟩))

def corePrint : Script In d (fun j z r => AddressWire.Binary.encode (core a sz j (i j z r))) :=
  placePrint (p:=p) (w:=size₀) (I:=fun j => Fin (users j) × Pin p)
    (e:=fun j _ _ => formula p (users j))
    (s:=fun j _ _ t => inputAt (K j) (D j) (source (users j) t))
    (t:=fun j z r => boardAt (B j) (K j) (flag a sz j (i j z r)))
    (tmp:=fun j _ _ => workAt (B j) (D j) (core_fits p (users j)))
    (base:=B) (reader p (test p) users (usersCount a sz))
    ((offsetCount a sz).add (flagNumber a sz slot)) (dataCount a sz) (by intros; rfl)

/-- A flat binary script for any public slot counter, including one
read from a surrounding user-independent scan loop. -/
def script : Script In d (fun j z r => AddressWire.Binary.encode (code a sz j z (i j z r))) :=
  let l := loadPrint a sz (i:=i) slot
  ((l.append (corePrint a sz (i:=i) slot)).append l).congr (by
    intros
    rw [code,encode_append,encode_append])

local notation "M" => fun j => 2*(a.uniform.time j+a.uniform.time j)+2

def slotIndex (j k : ℕ) := index0 (M j) k

def slotReader {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d f) : Counter In d (fun j z r => (slotIndex a j (f j z r)).val) :=
  ((Read.lt idx (slotCount a sz)).chooseCounter idx (Counter.const 0)).congr (by
    intro j z r _
    by_cases h : f j z r < M j <;> simp [slotIndex,index0,h])

/-- All marker calls concatenated for checking the complete family.
The composable script above can insert the surrounding oracle calls. -/
def listing (j : ℕ) (z : Packet p (users j) (caps j)) :=
  (List.finRange (M j)).flatMap (code a sz j z)

def allScript : Script In d (fun j z _ => AddressWire.Binary.encode (listing a sz j z)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => slotIndex a j (atReg 1 r)) (slotReader a sz idx)
  (Script.each (slotCount a sz)
    (g:=fun j z _ k => AddressWire.Binary.encode (code a sz j z (slotIndex a j k))) one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,slotIndex,Routed.Joint.Switch.Focus.index0_val,
        AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
