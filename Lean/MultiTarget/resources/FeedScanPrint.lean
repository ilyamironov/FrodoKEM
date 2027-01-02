import FeedLookup
import FeedMask
import FeedRow
import FeedPrint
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
open AddressWire.Binary (encode_append)
open private Feed.mask_join from FeedMask

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "In" => packetInput p users caps true
local notation "M" => fun j => 2*(a.uniform.time j+a.uniform.time j)+2
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

/-- The mask is printed twice at the translated positions, once before
    and once after the shared expansion operation. -/
def askPrint : Script In d (fun j z _ => AddressWire.Binary.encode
    (Route.lift a sz j (scanFragment a sz j z).code)) :=
  let mask := maskPrint a sz d
  ((mask.append (lookupPrint a sz d)).append mask).congr (by
    intro j z r _
    rw [OracleKernel.scan_placed]
    simp only [Feed.mask_join])

variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

def rowScript : Script In d (fun j z r => AddressWire.Binary.encode (row a sz j z (i j z r))) :=
  let seed := script a sz (i:=i) slot
  let ask := askPrint a sz (d:=d)
  let mark := Route.script a sz (i:=i) slot
  (seed.append (ask.append (mark.append (ask.append seed)))).congr (by
    intro j z r _
    simp only [row,encode_append])

/-- The typed fold composes its tail before its head. Reverse the
    public counter at generation time to match its physical order. -/
def reverseSlot (j k : ℕ) := slotIndex a j (M j - 1 - k)

def reverseReader {f : ∀ j, Packet p (users j) (caps j) → List ℕ → ℕ}
    (idx : Counter In d f) : Counter In d (fun j z r => (reverseSlot a j (f j z r)).val) :=
  slotReader a sz (((slotCount a sz).sub (Counter.const 1)).sub idx)

omit hu hc in
private theorem descending (j : ℕ) :
    List.ofFn (fun k : Fin (M j) => reverseSlot a j k.val) = (List.finRange (M j)).reverse := by
  rw [List.finRange]
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  simp only [List.length_ofFn,reverseSlot]
  exact Routed.Joint.Switch.Focus.index0_val (M j) ⟨M j-1-k,by
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_succ _) (by decide))⟩

def scanScript : Script In d (fun j z _ => AddressWire.Binary.encode (gather a sz j z)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := rowScript a sz (i:=fun j _ r => reverseSlot a j (atReg 1 r)) (reverseReader a sz idx)
  (Script.each (slotCount a sz)
    (g:=fun j z _ k => AddressWire.Binary.encode (row a sz j z (reverseSlot a j k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [gather,rows,← descending a j,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.map_ofFn]
      rfl)

def scanPrinter := (scanScript a sz (d:=0)).uniform


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
