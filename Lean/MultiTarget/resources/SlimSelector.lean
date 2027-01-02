import SlimReplay
import PublicOpcode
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
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing formulaGates reverseTag fields)
open Joint.Switch.Focus.Guard (BatchAt)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)
open Control.Structural (Pass)
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Pulse (clock)
open Selector
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time

def opRows (d : ℕ) : OpcodeRows a d C := by
  letI : ∀ i, NeZero ((ofFamily a sz).u i) := hu
  letI : ∀ i, NeZero ((ofFamily a sz).c i) := hc
  intro op
  exact Step.layerReader (ofFamily a sz) (Step.stateRows (ofFamily a sz) (d+2+2) op)
    (Step.routes (ofFamily a sz) (d+2+2+2) op) (Slim.remaining a sz d)

def pendingRows : Pending a 3 C phaseAt (atReg 0) where
  time := (Selector.complete a sz).time
  opcode := opRows a sz 3

variable {d : ℕ} {pass : List ℕ → Pass} {tick : List ℕ → ℕ} (rs : Pending a d C pass tick)

def initialRow (time : Counter (PacketBits p U C) d
    (fun i _ r => Rank.position (clock (4*Q i) (pass r) (tick r) 0))) :
    BatchAt p U C (d+2) (fun i z r =>
      start (W i) (Q i) z (pass r.tail.tail) (tick r.tail.tail) (a.code i z.1.keys).length) :=
  @seedReader (ofFamily a sz) ‹∀ i, NeZero (U i)› (d+2) _ (Slim.count a sz (d+2))
    (fun r => pass r.tail.tail) (fun r => tick r.tail.tail) time.weaken.weaken

def rowStack : Layers.Reader (PacketBits p U C) d (missing p) (fun i z r =>
    stack (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys))
    (fun i _ _ => asLayer (finish p (W i) (U i) (C i) (Q i))) :=
  Slim.replayRows a sz
    (pre:=fun _ _ _ => Layers.blank)
    (init:=fun i z r => asLayer (start (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys).length))
    (step:=fun i z _ => order (W i) (Q i) z)
    Layers.Row.empty (Layers.Row.batch reverseTag rfl (initialRow a sz (pass:=pass) (tick:=tick) rs.time))
    (fun op => Layers.Row.batch reverseTag rfl (rs.opcode op))
    (Layers.Row.batch reverseTag rfl (extractReader (ofFamily a sz) d))

def inOrder : Indexed (PacketBits p U C) d (missing p) (fun i z r =>
    serial (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys)) :=
  (rowStack a sz rs).compile reverseTag rfl (Counter.const 0)
    (Address.number (ofFamily a sz) d targetSize)
    (Address.number (ofFamily a sz) d scratchStart)

def byIndex (back : Bool) : Indexed (PacketBits p U C) d (missing p) (fun i z r =>
    (localRow a (pass:=pass) (tick:=tick) back i z r).map erase) := by
  cases back
  · exact (inOrder a sz rs).congr (fun i z r _ =>
      (Selector.physical (W i) (Q i) z (pass r) (tick r) _ (a.uniform.length i z.1.keys)).symm)
  · refine ((inOrder a sz rs).reverse.retag reverseTag rfl).congr ?_
    intro i z r _
    rw [← Selector.physical (W i) (Q i) z (pass r) (tick r) _ (a.uniform.length i z.1.keys)]
    simp only [localRow,ite_true,List.map_reverse,List.map_map,Function.comp_def]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro g _
    exact (undo g).symm

/-- Gate-by-gate binary stream on the public input for either direction.
The enclosing script supplies the pass and tick registers. -/
def emitSelector (back : Bool) : Script (PacketBits p U C) d (fun i z r =>
    let xs := SynthReader.Selector.forward (W i) (2*Q i) z (a.code i z.1.keys)
      (a.uniform.length i z.1.keys) (pass r) (tick r)
    SynthReader.bits (if back then daggerBlock xs else xs)) :=
  (localStream (W:=fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i))
    (fun _ => SynthReader.Selector.positive ..)
    (localRow a (pass:=pass) (tick:=tick) back) (byIndex a sz rs back)).congr
      (fun i z r _ => congrArg SynthReader.bits (emitted a (pass:=pass) (tick:=tick) back i z r))

end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
