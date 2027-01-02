import LowPass
import LowQuery
import FeedScanBudget

/-! A user loop prints two direct queries around each digest copy. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (index0 index0_val safe)
open AddressWire.Binary (encode_append)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
local notation "In" => packetInput p users caps true
open Mark.Route (usersCount)
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

def fetchScript {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (users j)}
    (idx : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (fetch a sz j z (i j z r))) :=
  let key := ShowKey.script a sz (i:=i) idx
  let query := Low.directPrint a sz (d:=d)
  let collect := script a sz (i:=i) idx
  (((key.append query).append collect).append (query.append key)).congr (by
    intro j z r _
    simp only [fetch,ShowKey.enter,ShowKey.leave,encode_append])

def passScript : Script In d (fun j z _ => AddressWire.Binary.encode (pass a sz j z)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := fetchScript a sz (i:=fun j _ r => index0 (users j) (atReg 1 r)) (safe idx sz.users)
  (Script.each (usersCount a sz)
    (g:=fun j z _ k => AddressWire.Binary.encode (fetch a sz j z (index0 (users j) k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [pass,index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def passPrinter := (passScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey
