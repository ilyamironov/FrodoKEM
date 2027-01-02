import PublicPrepare
import PublicStackBind
import PublicDecision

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
namespace Series
open SynthReader (bits)
open SynthReader.Selector (forward Phase pass)
open Stack (bindReg under)
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
variable {d : ℕ} {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}

def lastTwo (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] :
    Script (PacketBits x.p x.u x.c) 0 (fun i z _ =>
      bits (Address.ops x i z) ++ bits (Decision.ops x i z)) :=
  (Binary.stream (Address.program x) (Address.reader x 0)).append
    (Binary.stream (Decision.program x) (Decision.reader x 0))

def test (i : ℕ) (z : Packet p (U i) (C i)) (idx : Option ℕ) :=
  bits (WideRead.Board.prepareOps (W i) (Q i) (K X i) z idx (a.code i z.1.keys)
    (a.uniform.length i z.1.keys)) ++ (bits (@Address.ops X hu i z) ++ bits (@Decision.ops X hu i z))

def detector (probe : Bool) (pos : Counter In d v) :
    Script In d (fun i z r => test a sz i z (if probe then some (v i z r) else none)) := by
  let head := under (Prepare.script a sz probe) d
  let body : Script In (d+1) _ := by
    rw [show d+1=1+d by omega]
    exact head
  let tail := (@lastTwo X hu hc).printer
  exact ((bindReg pos body).append (Script.lift tail)).congr (by intros;rfl)

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
