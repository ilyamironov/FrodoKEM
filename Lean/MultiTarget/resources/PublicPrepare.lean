import PublicPrepareMerge
import PublicControlRead

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
open Assembler (literal)
open Demand.Binary (encode)
namespace Prepare
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C

def script (probe : Bool) : Script In 1 (fun i z r => SynthReader.bits
    (WideRead.Board.prepareOps (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
      (a.code i z.1.keys) (a.uniform.length i z.1.keys))) :=
  let start := Script.fixed (input:=In) (d:=1) (encode (p:=p) [literal .boot])
  let stop := Script.fixed (input:=In) (d:=1) (encode (p:=p) [literal .reset,literal .tail,literal .reset])
  let first := (start.append (load X)).append (Selector.ControlRow.emit a sz probe)
  ((first.append (@transform X hu hc)).append stop).congr (fun i z r _ =>
    merge (Loader.ops X i z)
      (WideRead.Board.ctrlOps (WideRead.Board.place p (W i) (U i) (C i) (Q i) (K X i))
        z (Selector.ControlRow.index probe r) (a.code i z.1.keys) (a.uniform.length i z.1.keys))
      (WideRead.Board.trOps (Transform.rack X i) z))
end Prepare
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
