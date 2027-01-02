import PresentCircuit
import PresentPrintMask
import RoutePrint

/-! Print a presentation for an arbitrary public user counter, or
enumerate every user for the standalone printer. The private port is
positioned by the same layout expression used by the direct oracle. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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
local notation "B" => Figure5LimitedEncoding.bits p
attribute [local irreducible] placeWidth

def script {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (users j)}
    (idx : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (code a sz j z (i j z r))) :=
  let address := fun k : Fin B => (offsetCount a sz (d:=d)).add
    (OracleKernel.pin a sz d OracleKernel.privateStart k.val
      (f:=fun j => (OracleKernel.directSrc a sz j k).val)
      (fun j => OracleKernel.direct_src a sz j k))
  let out := (dataCount a sz (d:=d)).add (Counter.const 0)
  let zero := zeroPrint (p:=p) (w:=W) (m:=B) (addr:=addr a sz)
    (tmp:=fun j => tmp a sz j) (flag:=fun j => enable a sz j) address (fun k => Counter.const k.val) out
  let translation := fun ctrl => maskPrint (p:=p) (w:=W) (m:=B)
    (addr:=addr a sz) (flag:=fun j => enable a sz j) (δ:=fun j z r => delta z (i j z r))
    ctrl address out (deltaReader (i:=i) idx)
  let side := (zero.append (translation false)).append zero
  ((side.append (translation true)).append side).congr (by
    intro j z r _
    simp only [code,exchange,flank,encode_append])

def listing (j : ℕ) (z : Packet p (users j) (caps j)) :=
  (List.finRange (users j)).flatMap (code a sz j z)

def allScript : Script In d (fun j z _ => AddressWire.Binary.encode (listing a sz j z)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => index0 (users j) (atReg 1 r)) (safe idx sz.users)
  (Script.each (usersCount a sz)
    (g:=fun j z _ k => AddressWire.Binary.encode (code a sz j z (index0 (users j) k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
