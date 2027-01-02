import FeedPrintGate
import RouteLift
import RoutePrintPin
import MonitorOracleMask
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
open AddressWire.Binary (encode encode_append)
open PublicGen
open MatrixOracle.Packed (PacketBits)
open OracleKernel
open OracleKernel.Start (firstPort secondPort tailPort hdr priv pub)

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] (d : ℕ)
local notation "In" => PacketBits p users caps
local notation "X" => PublicGen.ofFamily a sz
local notation "D" => placeWidth a sz
local notation "B" => fun j => dataBits p (users j)
local notation "K" => fun j => pool p (users j)
local notation "size₀" => width a sz

/-- Compute the original address before translating it onto the extended
    board. In particular the original address convention for a failed
    bounds check is respected by the translation. -/
private def maskBit (e : PublicGen.Expr) (b : ℕ) :
    UniformCircuit.Routine.Streaming.Script In d (fun j _ _ =>
      AddressWire.Binary.encode (lift a sz j (Traces.flip p (D j) (e.eval X j + b)))) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  let raw := (Address.number X d e).add (Counter.const b)
  let idx := Traces.address (W:=D) (Address.number X d (placementExpr p)) raw
  exact flipPrint (p:=p) (w:=size₀)
    (u:=fun j _ _ => boardAt (B j) (K j) (Traces.wire (D j) (e.eval X j + b)))
    ((offsetCount a sz (d:=d)).add idx)

omit hu hc in
private theorem mask_join (j : ℕ) (x y : List (AddressWire.Instr p (D j+1))) :
    AddressWire.Binary.encode (lift a sz j (x ++ y)) =
      AddressWire.Binary.encode (lift a sz j x) ++ AddressWire.Binary.encode (lift a sz j y) := by
  rw [← encode_append]
  exact congrArg AddressWire.Binary.encode (AddressWire.Install.append (shift (B j) (K j) (D j)) x y)

private def maskRange (e : PublicGen.Expr) :
    (xs : List ℕ) → UniformCircuit.Routine.Streaming.Script In d (fun j _ _ =>
      AddressWire.Binary.encode (lift a sz j (Traces.start p (D j) (e.eval X j) xs)))
  | [] => Script.fixed []
  | b::bs => ((maskBit a sz d e b).append (maskRange e bs)).congr (by
      intros
      simp only [Traces.start,List.flatMap_cons,mask_join])

private def maskChunk {n : ℕ} (e : PublicGen.Expr) (v : Bits n) :
    UniformCircuit.Routine.Streaming.Script In d (fun j _ _ => AddressWire.Binary.encode (lift a sz j (Start.trace p (D j) (e.eval X j) v))) :=
  maskRange a sz d e ((AddressWire.Mask.selected v).map Fin.val)

/-- Print the six shifted intervals of the initialization mask using
    only the size counters, at any enclosing loop depth. -/
def maskPrint :
    UniformCircuit.Routine.Streaming.Script In d (fun j z _ => AddressWire.Binary.encode (lift a sz j (OracleKernel.startMask a sz j z))) :=
  ((maskChunk a sz d 0 (hdr p)).append
    (((maskChunk a sz d firstPort (priv p)).append (maskChunk a sz d secondPort (priv p))).append
      ((maskChunk a sz d privateStart (priv p)).append
        ((maskChunk a sz d publicStart (Start.pub p)).append (maskChunk a sz d (tailPort p) (hdr p)))))).congr (by
    intro i v r _
    rw [Start.layout,Start.marks]
    simp only [mask_join,show (0 : PublicGen.Expr).eval X i = 0 from rfl])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
