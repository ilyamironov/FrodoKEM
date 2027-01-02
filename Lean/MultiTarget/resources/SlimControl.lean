import SlimReplay
import PublicPrepare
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
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Slim
open Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source (Cipher)
open Source.Adaptive.Readout.Hardware (Device)
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime rows)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ}
open Joint.Switch.Focus (reverseTag fields)
open Expr (K)
open Selector.ControlRow
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
variable (probe : Bool)

def controlRows : Layers.Reader In 1 (missing p)
    (fun i z r => @Selector.ControlRow.layers X hu i z (Selector.ControlRow.index probe r) (a.code i z.1.keys))
    (fun i _ _ => asLayer (detectorFinish p (W i) (U i) (C i))) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  let position := Counter.reg (input:=In) (d:=1) ⟨0,by decide⟩
  exact Slim.replayRows a sz
    (pre:=fun _ _ _ => Layers.blank)
    (init:=fun i z r => asLayer (detectorStart (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
      (a.code i z.1.keys).length))
    (step:=fun i z _ => nextLayer (W i) z)
    Layers.Row.empty (Layers.Row.batch reverseTag rfl (detectorStartReader X
      (Slim.count a sz 3) probe position.weaken.weaken))
    (fun op => Layers.Row.batch reverseTag rfl (detectorAdvanceReader X (Slim.remaining a sz 1) op))
    (Layers.Row.batch reverseTag rfl (detectorFinishReader X 1))

def controlIndex : Indexed In 1 (missing p) (fun i z r => (localGates a sz probe i z r).map fields) :=
  ((controlRows a sz probe).compile reverseTag rfl (Counter.const 0)
    (Address.number X 1 Address.bankEnd) (Address.number X 1 controlBase)).congr
      (fun i z r _ => (@Selector.ControlRow.physical X hu i z (Selector.ControlRow.index probe r) (a.code i z.1.keys)
        (a.uniform.length i z.1.keys)).symm)

def emitControl : Script In 1 (fun i z r => Demand.Binary.encode (Assembler.ins
    (WideRead.Board.ctrlOps (WideRead.Board.place p (W i) (U i) (C i) (Q i) (K X i))
      z (Selector.ControlRow.index probe r) (a.code i z.1.keys) (a.uniform.length i z.1.keys)))) :=
  Binary.emit (g:=localGates a sz probe) (controlIndex a sz probe)

open Assembler (literal)
open Demand.Binary (encode)
open Prepare (load transform merge)
def prepare (probe : Bool) : Script In 1 (fun i z r => SynthReader.bits
    (WideRead.Board.prepareOps (W i) (Q i) (K X i) z (Selector.ControlRow.index probe r)
      (a.code i z.1.keys) (a.uniform.length i z.1.keys))) :=
  let start := Script.fixed (input:=In) (d:=1) (encode (p:=p) [literal .boot])
  let stop := Script.fixed (input:=In) (d:=1) (encode (p:=p) [literal .reset,literal .tail,literal .reset])
  let first := (start.append (load X)).append (emitControl a sz probe)
  ((first.append (@transform X hu hc)).append stop).congr (fun i z r _ =>
    merge (Loader.ops X i z)
      (WideRead.Board.ctrlOps (WideRead.Board.place p (W i) (U i) (C i) (Q i) (K X i))
        z (Selector.ControlRow.index probe r) (a.code i z.1.keys) (a.uniform.length i z.1.keys))
      (WideRead.Board.trOps (Transform.rack X i) z))
end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
