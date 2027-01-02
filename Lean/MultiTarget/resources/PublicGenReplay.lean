import PublicGenStart
import PublicGenBlock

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

/-! The public selector scheduler reads the actual source length and
the opcode at the requested layer. Forward and adjoint streams share
one layer description. The initial and final layers are computed
from the public lengths and stack. Only opcode formulas are supplied. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing formulaGates reverseTag fields)
open Joint.Switch.Focus.Guard (length BatchAt)
open Control.Structural (Pass)
open Source.Adaptive.Readout.Packed.Tick.Sweep (wires)

variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C) [∀ i, NeZero (U i)]
    (pass : List ℕ → Pass) (tick : List ℕ → ℕ)
local notation "Q" => a.uniform.time

abbrev OpcodeRows (d : ℕ) (C : ℕ → ℕ) :=
  ∀ op, BatchAt p U C (d+2) (fun i z r =>
    advance (W i) (Q i) z (Layers.pending (a.code i z.1.keys).length r) op)

open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Pulse (clock)

structure Pending (d : ℕ) (C : ℕ → ℕ) (pass : List ℕ → Pass) (tick : List ℕ → ℕ) where
  time : Counter (PacketBits p U C) d
    (fun i _ r => Rank.position (clock (4*Q i) (pass r) (tick r) 0))
  opcode : OpcodeRows a d C

/-- The top two registers carry the tick and the probe number. -/
def boot (ops : OpcodeRows a (d+2) C) :
    Pending a (d+2) C (fun _ => .boot) (atReg 0) :=
  let x := ofFamily a sz
  ⟨clockRank x (d+2) (fun _ => .boot) (atReg 0) (bootRank x (d+2))
    (Counter.reg ⟨0,by omega⟩),ops⟩

def pre (ops : OpcodeRows a (d+2) C) :
    Pending a (d+2) C (fun r => .pre (atReg 1 r)) (atReg 0) :=
  let x := ofFamily a sz
  ⟨clockRank x (d+2) (fun r => .pre (atReg 1 r)) (atReg 0)
    (preRank x (d+2) (atReg 1) (Counter.reg ⟨1,by omega⟩)) (Counter.reg ⟨0,by omega⟩),ops⟩

def post (ops : OpcodeRows a (d+2) C) :
    Pending a (d+2) C (fun r => .post (atReg 1 r)) (atReg 0) :=
  let x := ofFamily a sz
  ⟨clockRank x (d+2) (fun r => .post (atReg 1 r)) (atReg 0)
    (postRank x (d+2) (atReg 1) (Counter.reg ⟨1,by omega⟩)) (Counter.reg ⟨0,by omega⟩),ops⟩

variable {pass tick} (rs : Pending a d C pass tick)

def initial (time : Counter (PacketBits p U C) d
    (fun i _ r => Rank.position (clock (4*Q i) (pass r) (tick r) 0))) :
    BatchAt p U C (d+2) (fun i z r =>
      start (W i) (Q i) z (pass r.tail.tail) (tick r.tail.tail) (a.code i z.1.keys).length) :=
  @seedReader (ofFamily a sz) ‹∀ i, NeZero (U i)› (d+2) _ (length a sz (d+2))
    (fun r => pass r.tail.tail) (fun r => tick r.tail.tail) time.weaken.weaken

def layers : Layers.Reader (PacketBits p U C) d (missing p) (fun i z r =>
    stack (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys))
    (fun i _ _ => asLayer (finish p (W i) (U i) (C i) (Q i))) :=
  Layers.programReader
    (pre:=fun _ _ _ => Layers.blank)
    (init:=fun i z r => asLayer (start (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys).length))
    (step:=fun i z _ => order (W i) (Q i) z)
    (ops:=fun i z _ => a.code i z.1.keys)
    (length a sz d) (sourceAt a sz true Layers.opcodeIndex)
    Layers.Row.empty (Layers.Row.batch reverseTag rfl (initial a sz (pass:=pass) (tick:=tick) rs.time))
    (fun op => Layers.Row.batch reverseTag rfl (rs.opcode op))
    (Layers.Row.batch reverseTag rfl (extractReader (ofFamily a sz) d))

def ordered : Indexed (PacketBits p U C) d (missing p) (fun i z r =>
    serial (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys)) :=
  (layers a sz rs).compile reverseTag rfl (Counter.const 0)
    (Address.number (ofFamily a sz) d targetSize)
    (Address.number (ofFamily a sz) d scratchStart)

def localRow (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (r : List ℕ) :=
  let xs := gates (W i) (Q i) z (pass r) (tick r) (a.code i z.1.keys)
    (a.uniform.length i z.1.keys)
  if back then xs.reverse.map Local.dagger else xs

theorem emitted (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (r : List ℕ) :
    ((localRow a (pass:=pass) (tick:=tick) back i z r).map Op.localGate) =
      let xs := SynthReader.Selector.forward (W i) (2*Q i) z (a.code i z.1.keys)
        (a.uniform.length i z.1.keys) (pass r) (tick r)
      if back then daggerBlock xs else xs := by
  cases back
  · rfl
  · simp only [localRow,daggerBlock,ite_true,List.map_reverse,SynthReader.Selector.forward,Source.Adaptive.Readout.Packed.Tick.gates,gates,List.map_map]
    rfl

def indexed (back : Bool) : Indexed (PacketBits p U C) d (missing p) (fun i z r =>
    (localRow a (pass:=pass) (tick:=tick) back i z r).map erase) := by
  cases back
  · exact (ordered a sz rs).congr (fun i z r _ =>
      (physical (W i) (Q i) z (pass r) (tick r) _ (a.uniform.length i z.1.keys)).symm)
  · refine ((ordered a sz rs).reverse.retag reverseTag rfl).congr ?_
    intro i z r _
    rw [← physical (W i) (Q i) z (pass r) (tick r) _ (a.uniform.length i z.1.keys)]
    simp only [localRow,ite_true,List.map_reverse,List.map_map,Function.comp_def]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro g _
    exact (undo g).symm

/-- Gate-by-gate binary stream on the public input for either direction.
The enclosing script supplies the pass and tick registers. -/
def stream (back : Bool) : Script (PacketBits p U C) d (fun i z r =>
    let xs := SynthReader.Selector.forward (W i) (2*Q i) z (a.code i z.1.keys)
      (a.uniform.length i z.1.keys) (pass r) (tick r)
    SynthReader.bits (if back then daggerBlock xs else xs)) :=
  (localStream (W:=fun i => wires p (W i) (U i) (C i) (Q i) (2*Q i))
    (fun _ => SynthReader.Selector.positive ..)
    (localRow a (pass:=pass) (tick:=tick) back) (indexed a sz rs back)).congr
      (fun i z r _ => congrArg SynthReader.bits (emitted a (pass:=pass) (tick:=tick) back i z r))

include rs in
theorem at_row (back : Bool) (i : ℕ) (z : Packet p (U i) (C i)) (r : List ℕ)
    (addr : SynthReader.Selector.Phase (Q i) × Fin (4*Q i))
    (hp : pass r = SynthReader.Selector.pass addr.1) (ht : tick r = addr.2.val)
    (buf : List Bool) (R : ℕ) (hd : r.length = d) (hR : (store r buf).length ≤ R) :
    let m := stream a sz rs back
    let input := UniformCircuit.Routine.home i (MatrixOracle.serial true z)
    let work := Box.home [] (store r buf)
    let source := Source.Adaptive.Readout.output a i z.1.keys
    let fit := Source.Adaptive.Readout.output_le a i z.1.keys
    m.program.OK input work () input work
      (SynthReader.bits (SynthReader.Selector.row (W i) (2*Q i) z source fit back addr))
      (m.time i R) := by
  intro m input work source fit
  have h := m.correct i z r buf R hd hR
  have eq : source = a.code i z.1.keys := (a.generated i z.1.keys).2
  simp only [hp,ht] at h
  have same (ys : List (Source.Opcode p)) (hy : ys.length ≤ Q i)
      (e : ys = a.code i z.1.keys) :
      SynthReader.Selector.row (W i) (2*Q i) z ys hy back addr =
        SynthReader.Selector.row (W i) (2*Q i) z (a.code i z.1.keys)
          (a.uniform.length i z.1.keys) back addr := by
    subst ys
    rfl
  rw [same source fit eq]
  exact h

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
