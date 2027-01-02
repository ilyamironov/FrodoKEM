import PublicTransformBoard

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
open Assembler (ins literal)
open Demand.Binary (encode)
open private Binary.framed from PublicGenBinary
namespace Prepare

def load (x : Input) : Script (PacketBits x.p x.u x.c) 1 (fun i z _ =>
    encode (ins (Loader.ops x i z))) :=
  let b := Loader.body (d:=1) (Γ:=root) x
  b.body.congr (fun n z r _ => (b.spec n z r trivial).1)

def transform (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] :
    Script (PacketBits x.p x.u x.c) 1 (fun i z _ => encode (ins
      (WideRead.Board.trOps (Transform.rack x i) z))) :=
  Binary.emit (g:=Transform.program x) (Transform.reader x 1)

theorem merge {w : ℕ} (l v t : List (Op p (w+1))) :
    encode (p:=p) [literal .boot] ++ encode (ins l) ++ encode (ins v) ++ encode (ins t) ++
      encode (p:=p) [literal .reset,literal .tail,literal .reset] =
        SynthReader.bits ((l ++ v) ++ t) := by
  rw [← Binary.framed]
  simp only [ins, Demand.Binary.encode,List.flatMap_append,List.append_assoc]
end Prepare
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
