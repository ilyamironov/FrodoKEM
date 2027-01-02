import CollectCircuit
import PresentPrintZero
import RoutePrint

/-! The digest copy has a fixed gate pattern. Only the position of the
target row depends on the loop counter. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (index0 index0_val safe)
open AddressWire.Binary (encode_append)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "W" => width a sz
local notation "B" => p.secBytes*8
attribute [local irreducible] placeWidth

def script {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (users j)}
    (idx : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (code a sz j (i j z r))) :=
  let base := offsetCount a sz (d:=d)
  Feed.blockPrint (p:=p) (w:=W) (m:=B)
    (g:=fun j z r k => .legacy (.localGate (.cx (control a sz j k) (target a sz j (i j z r) k))))
    (fun k => Present.cxPrint (p:=p) (w:=W)
      (u:=fun j _ _ => control a sz j k) (v:=fun j z r => target a sz j (i j z r) k)
      (base.add (OracleKernel.pin a sz d (OracleKernel.privateStart + PublicGen.Expr.hash)
        k.val (f:=fun j => (OracleKernel.directDst a sz j k).val)
        (fun j => OracleKernel.direct_dst a sz j k)))
      ((base.add (bankNumber a sz idx k)).congr (by
        intro j z r _
        simp only [target,boardAt,Fin.val_natAdd,dst_pos,offset])))
    (List.finRange B)

def listing (j : ℕ) :=
  (List.finRange (users j)).flatMap (code a sz j)

def allScript : Script In d (fun j _ _ => AddressWire.Binary.encode (listing a sz j)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => index0 (users j) (atReg 1 r)) (safe idx sz.users)
  (Script.each (usersCount a sz)
    (g:=fun j _ _ k => AddressWire.Binary.encode (code a sz j (index0 (users j) k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
