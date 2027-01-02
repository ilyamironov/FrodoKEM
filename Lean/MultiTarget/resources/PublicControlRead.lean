import PublicControlMatch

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
namespace Selector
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
open Joint.Switch.Focus.Guard (length)
open Expr (K)
namespace ControlRow
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
variable (probe : Bool)

def index (probe : Bool) (r : List ℕ) :=
  if probe then some (atReg 0 r) else none

def scan : Layers.Reader In 1 (missing p)
    (fun i z r => @layers X hu i z (index probe r) (a.code i z.1.keys))
    (fun i _ _ => asLayer (detectorFinish p (W i) (U i) (C i))) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  letI : ∀ i, NeZero ((X).c i) := hc
  let position := Counter.reg (input:=In) (d:=1) ⟨0,by decide⟩
  exact Layers.programReader
    (pre:=fun _ _ _ => Layers.blank)
    (init:=fun i z r => asLayer (detectorStart (W i) (Q i) (K X i) z (index probe r)
      (a.code i z.1.keys).length))
    (step:=fun i z _ => nextLayer (W i) z)
    (ops:=fun i z _ => a.code i z.1.keys)
    (length a sz 1) (sourceAt a sz true Layers.opcodeIndex)
    Layers.Row.empty (Layers.Row.batch reverseTag rfl (detectorStartReader X
      (length a sz 3) probe position.weaken.weaken))
    (fun op => Layers.Row.batch reverseTag rfl (detectorAdvanceReader X (Step.remaining a sz 1) op))
    (Layers.Row.batch reverseTag rfl (detectorFinishReader X 1))

def localGates : PulseEmit.Program p U C (Loader.width X) :=
  fun i z r => @program X hu i z (index probe r) (a.code i z.1.keys) (a.uniform.length i z.1.keys)

def direct : Indexed In 1 (missing p) (fun i z r => (localGates a sz probe i z r).map fields) :=
  ((scan a sz probe).compile reverseTag rfl (Counter.const 0)
    (Address.number X 1 Address.bankEnd) (Address.number X 1 controlBase)).congr
      (fun i z r _ => (@physical X hu i z (index probe r) (a.code i z.1.keys)
        (a.uniform.length i z.1.keys)).symm)

def emit : Script In 1 (fun i z r => Demand.Binary.encode (Assembler.ins
    (WideRead.Board.ctrlOps (WideRead.Board.place p (W i) (U i) (C i) (Q i) (K X i))
      z (index probe r) (a.code i z.1.keys) (a.uniform.length i z.1.keys)))) :=
  Binary.emit (g:=localGates a sz probe) (direct a sz probe)
end ControlRow
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
