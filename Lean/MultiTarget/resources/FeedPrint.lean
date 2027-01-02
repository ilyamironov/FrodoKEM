import FeedCircuit
import FeedPrintBundle
import RoutePrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
open private Route.num Route.scan from RouteNumbers
variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "W" => width a sz
local notation "M" => fun j => 2*(a.uniform.time j+a.uniform.time j)+2
attribute [local irreducible] placeWidth

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

/-- A public counter determines the slot. No other address or data
    depends on the packet contents or any query response. -/
def script : Script In d (fun j z r => AddressWire.Binary.encode (code a sz j (i j z r))) :=
  let start := Route.num a sz (d:=d) Route.scan
  let base := offsetCount a sz (d:=d)
  let data := dataCount a sz (d:=d)
  bundlePrint (p:=p) (w:=W) (m:=8*p.seedSEBytes)
    (b:=fun j _ _ => branch a sz j)
    (o:=fun j z r => occupied a sz j (i j z r))
    (v:=fun j z r => hasSeed a sz j (i j z r))
    (f:=fun j _ _ => tmp a sz j 0) (g:=fun j _ _ => tmp a sz j 1)
    (s:=fun j z r => bitIn a sz j (i j z r))
    (t:=fun j _ _ => bitOut a sz j)
    (base.add (start.add (Counter.const 0)))
    (base.add (slotNumber a sz slot (.inl ())))
    (base.add (slotNumber a sz slot (.inr (.inr (.inl ())))))
    (data.add (Counter.const 0)) (data.add (Counter.const 1))
    (fun k => base.add (slotNumber a sz slot
      (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k))))))
    (fun k => base.add (start.add (Counter.const (1+(8*p.seedSEBytes+k.val)))))

def listing (j : ℕ) := (List.finRange (M j)).flatMap (code a sz j)

/-- A separate closed printer lists each feed once for accounting.
    The composable script above emits it at any loop depth. -/
def allScript : Script In d (fun j _ _ => AddressWire.Binary.encode (listing a sz j)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => slotIndex a j (atReg 1 r)) (slotReader a sz idx)
  (Script.each (slotCount a sz)
    (g:=fun j _ _ k => AddressWire.Binary.encode (code a sz j (slotIndex a j k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,slotIndex,Routed.Joint.Switch.Focus.index0_val,
        AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
