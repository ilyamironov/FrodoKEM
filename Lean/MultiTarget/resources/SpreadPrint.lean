import SpreadCircuit
import SpreadPrintGate
import FeedScanPrint

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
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
open AddressWire.Binary (encode_append)
open private Feed.descending from FeedScanPrint

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "W" => width a sz
local notation "M" => fun j => 2*(a.uniform.time j+a.uniform.time j)+2
attribute [local irreducible] placeWidth pool

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))
local notation "prev₀" => fun j z r => tmp a sz j (Fin.castSucc (i j z r))
local notation "next₀" => fun j z r => tmp a sz j (Fin.succ (i j z r))
local notation "hit₀" => fun j z r => hit a sz j (i j z r)

/-- The selector's initialized bits supply consecutive prefix wires. The
    first answer wire is immediately after the M stored hit flags. -/
def riseScript : Script In d (fun j z r => AddressWire.Binary.encode (rise a sz j (i j z r))) :=
  let base := offsetCount a sz (d:=d)
  let port := Counter.const (input:=In) (d:=d) (portWidth p)
  let left := base.add (port.add slot)
  let right := base.add (port.add (slot.add (Counter.const 1)))
  let flag := base.add (flagNumber a sz slot)
  let answer := flagNumber a sz (slotCount a sz (d:=d))
  let init := Present.cxPrint (p:=p) (w:=W) (u:=hit₀) (v:=next₀) flag right
  let prior := Feed.ccxPrint (p:=p) (w:=W) (u:=prev₀) (v:=hit₀) (t:=next₀) left flag right
  let copy := transferPrint (p:=p) (w:=W) (m:=addressWidth p)
    (e:=fun j _ _ => enable a sz j) (f:=next₀) (t:=fun j _ _ => tag a sz j)
    (o:=fun j z r => occ a sz j (i j z r)) (s:=fun j z r => key a sz j (i j z r))
    (v:=fun j _ _ => target a sz j)
    ((dataCount a sz).add (Counter.const 0)) right (base.add (answer.add (Counter.const 0)))
    (base.add (slotNumber a sz slot (.inl ())))
    (fun k => base.add (slotNumber a sz slot (.inr (.inl k))))
    (fun k => base.add (answer.add (Counter.const (1+k.val))))
  let finish := Present.cxPrint (p:=p) (w:=W) (u:=prev₀) (v:=next₀) left right
  (((init.append prior).append copy).append finish).congr (by
    intro j z r _
    simp only [rise,detect,advance,encode_append]
    simp only [AddressWire.Binary.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil])

def fallScript : Script In d (fun j z r => AddressWire.Binary.encode (fall a sz j (i j z r))) :=
  let base := offsetCount a sz (d:=d)
  let port := Counter.const (input:=In) (d:=d) (portWidth p)
  let left := base.add (port.add slot)
  let right := base.add (port.add (slot.add (Counter.const 1)))
  let flag := base.add (flagNumber a sz slot)
  let start := Present.cxPrint (p:=p) (w:=W) (u:=prev₀) (v:=next₀) left right
  let prior := Feed.ccxPrint (p:=p) (w:=W) (u:=prev₀) (v:=hit₀) (t:=next₀) left flag right
  let finish := Present.cxPrint (p:=p) (w:=W) (u:=hit₀) (v:=next₀) flag right
  (start.append (prior.append finish)).congr (by
    intro j z r _
    simp only [fall,erase,AddressWire.Binary.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil])

def upScript : Script In d (fun j _ _ => AddressWire.Binary.encode ((List.finRange (M j)).flatMap (rise a sz j))) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := riseScript a sz (i:=fun j _ r => slotIndex a j (atReg 1 r)) (slotReader a sz idx)
  (Script.each (slotCount a sz)
    (g:=fun j _ _ k => AddressWire.Binary.encode (rise a sz j (slotIndex a j k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [slotIndex,Routed.Joint.Switch.Focus.index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

/-- Reflect the public counter to emit the cleanup gates in descending
    order, without saving or reading back the preceding listing. -/
def downScript : Script In d
    (fun j _ _ => AddressWire.Binary.encode ((List.finRange (M j)).reverse.flatMap (fall a sz j))) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := fallScript a sz (i:=fun j _ r => Feed.reverseSlot a j (atReg 1 r))
    (Feed.reverseReader a sz idx)
  (Script.each (slotCount a sz)
    (g:=fun j _ _ k => AddressWire.Binary.encode (fall a sz j (Feed.reverseSlot a j k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [← Feed.descending a j,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.map_ofFn]
      rfl)

def script : Script In d (fun j _ _ => AddressWire.Binary.encode (code a sz j)) :=
  ((upScript a sz).append (downScript a sz)).congr (by
    intro j z r _
    simp only [code,rows,encode_append])

def printer := (script a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
