import LowCorePlan
import LowExprPrint
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Source.Adaptive.Readout (Rank)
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
attribute [local irreducible] placeWidth

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    {d : ℕ}
local notation "In" => packetInput p users caps true
local notation "D" => placeWidth a sz
local notation "B" => fun j => dataBits p (users j)
variable {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (2*(a.uniform.time j+a.uniform.time j)+2)}
    (slot : Counter (packetInput p users caps true) d (fun j z r => (i j z r).val))

local notation "bd" => fun j z r => circuit a sz j (i j z r)
private def oneProbe (b : Fin 3) : Script In (d+2) (fun j z r =>
    AddressWire.Binary.encode (checkBit (bd j z (r.drop 2)) (index0 (users j) (atReg 1 r), b))) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  Low.print p (probe p b) (w:=D)
    (s:=fun j _ r t => src a sz j (index0 (users j) (atReg 1 r),t))
    (t:=fun j _ r => memo a sz j (index0 (users j) (atReg 1 r),b))
    (tmp:=fun j z r => frames (bd j z (r.drop 2)) b)
    (probeIn a sz idx) (probeOut a sz idx b)
    (probeTmp a sz (i:=fun j z r => i j z (r.drop 2)) b)

def corePrint : Script In d (fun j z r => AddressWire.Binary.encode (mark (bd j z r))) :=
  let c := visitsPrint (p:=p) (w:=D) (U:=users) (d:=d)
    (xs:=fun j z r => checkBit (bd j z r)) (Route.usersCount a sz) (oneProbe a sz (i:=i))
  ((c.append (decideHitPrint a sz (i:=i) slot)).append c).congr (by
    intros
    simp only [mark,compute,encode_append])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
