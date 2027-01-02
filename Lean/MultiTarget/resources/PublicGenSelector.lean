import PublicGen
import ReaderGuard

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

/-! A numerical layout for the padded compact selector. The blank layer
lets the two-stage opcode reader supply its usual offsets. It has no
gates, no cells and no scratch. Unlike the dense replay, the seed layer
is wired straight to the live history. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields fields_dagger formulaGates singleBatch single_realizes reverseTag)
open Joint.Switch.Focus.Guard (normal)
open Control.Structural (Pass)
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Hardware (Device Fn single)
open Source.Adaptive.Readout.Packed (HistoryPin)
open Source.Adaptive.Readout.Packed.Tick (controller stages seed layer extract chain)
open Source.Adaptive.Readout.Packed.Tick.Sweep (board wires)

variable {p : Profile} {w u c n q : ℕ} [NeZero u]
def erase (g : Local (Header p) n) := SynthReader.Gate.parts (Op.localGate g)

theorem undo (g : Local (Header p) n) :
    erase g.dagger = Indexed.replace reverseTag (erase g) := by
  cases n with
  | zero => rfl
  | succ n => exact fields_dagger g

def asLayer (v : Formula.Batch (Token p)) := Formula.Batch.layer (formulaGates p) v reverseTag

def history (p : Profile) (w q : ℕ) (_ : ℕ) (j : HistoryPin p w (2*q)) := j.val

def start (w q : ℕ) (z : Packet p u c) (A : Pass) (i k : ℕ) :=
  singleBatch p (seed (Source.Adaptive.Readout.Packed.rows z) (Physical.emptyEntry p w)
    (2*q) (4*q) A i k) (history p w q) Device.consecutive

def advance (w q : ℕ) (z : Packet p u c) (k : ℕ) (op : Source.Opcode p) :=
  normal p (layer (w:=w) (b:=4*q) (k:=k) (Source.Adaptive.Readout.Packed.rows z) op)

def finish (p : Profile) (w u c q : ℕ) :=
  normal p (extract (p:=p) (w:=w) (u:=u) (c:=c) (b:=4*q))

def order (w q : ℕ) (z : Packet p u c) := fun k op => asLayer (advance w q z k op)

def stack (w q : ℕ) (z : Packet p u c) (A : Pass) (i : ℕ) (ops : List (Source.Opcode p)) :=
  Layers.program Layers.blank (asLayer (start w q z A i ops.length)) (order w q z) ops

section
variable {I J O : Type} [Fintype J] [Rank J] [Fintype O] [Rank O]

def Matches (p : Profile) (n : ℕ) {f : Fn I O} (b : Device f) (src : ℕ → I → ℕ)
    (xs : List (Layers.Layer (Token p))) (last : Layers.Layer (Token p)) :=
  ∀ s t base, Device.Realizes b (erase (p:=p) (n:=n)) reverseTag
    (src s) (Device.consecutive t) s t base xs last

theorem terminal (hn : 0 < n) (F : O → NormalForm.BitCircuit.Expr I) (src : ℕ → I → ℕ) :
    Matches p n (single F) src [] (asLayer (singleBatch p F src Device.consecutive)) := by
  cases n with
  | zero => omega
  | succ n =>
    intro s t base
    exact single_realizes p n F src Device.consecutive s t base

theorem push (hn : 0 < n) (F : J → NormalForm.BitCircuit.Expr I) (src : ℕ → I → ℕ)
    {f : Fn J O} {b : Device f} {xs : List (Layers.Layer (Token p))}
    {last : Layers.Layer (Token p)} (tail : Matches p n b Device.consecutive xs last) :
    Matches p n ((single F).prepend b) src
      (asLayer (singleBatch p F src Device.consecutive)::xs) last := by
  intro s t base
  exact Device.Realizes.prepend undo rfl
    (terminal hn F src s _ base) (tail _ t _)

end

variable (w q : ℕ) (z : Packet p u c) (A : Pass) (i : ℕ) (ops : List (Source.Opcode p))
local notation "d" => Source.Adaptive.Readout.Packed.rows z
local notation "endRow" => asLayer (finish p w u c q)
local notation "N" => wires p w u c q (2*q)
local notation "target" => (2*q) * Physical.entryWidth p w
local notation "base" => target + Source.Adaptive.Readout.Packed.Tick.payloadWidth p w u (4*q)

theorem stages_match (hn : 0 < n) :
    Matches p n (stages (w:=w) d (4*q) ops) Device.consecutive
      (Layers.replay (order w q z) ops) endRow := by
  induction ops with
  | nil => exact terminal hn extract Device.consecutive
  | cons op xs ih => exact push hn (layer (w:=w) (b:=4*q) (k:=xs.length) d op) Device.consecutive ih

def gates (fit : ops.length ≤ q) :=
  (controller d (Physical.emptyEntry p w) (2*q) (4*q) A i ops).emit
    (board d (Physical.emptyEntry p w) (2*q) ops fit A i) (Header p)

def serial := Layers.run reverseTag endRow 0 target base (stack w q z A i ops)

theorem physical (fit : ops.length ≤ q) : (gates w q z A i ops fit).map erase = serial w q z A i ops := by
  have hn : 0 < N := SynthReader.Selector.positive ..
  have h := push hn (seed d (Physical.emptyEntry p w) (2*q) (4*q) A i ops.length)
    (history p w q) (stages_match w q z ops hn)
  let f := board d (Physical.emptyEntry p w) (2*q) ops fit A i
  have placed := (h base target base).emit f
    ⟨fun _ => rfl, fun _ => rfl, fun _ => by
      change target + (_ + _) = (target + _) + _
      exact (Nat.add_assoc ..).symm⟩
  rw [serial,stack,Layers.program,Layers.run]
  simp only [Layers.blank,Layers.backward,List.reverse_nil,List.map_nil,
    List.nil_append,List.append_nil,Nat.add_zero]
  exact placed

theorem forward (fit : ops.length ≤ q) :
    (SynthReader.Selector.forward w (2*q) z ops fit A i).map SynthReader.Gate.parts =
      serial w q z A i ops := by
  change ((gates w q z A i ops fit).map Op.localGate).map SynthReader.Gate.parts = _
  rw [List.map_map]
  exact physical w q z A i ops fit

theorem inverse (fit : ops.length ≤ q) :
    (daggerBlock (SynthReader.Selector.forward w (2*q) z ops fit A i)).map
        SynthReader.Gate.parts = Layers.backward reverseTag (serial w q z A i ops) := by
  rw [← physical w q z A i ops fit,Layers.backward,daggerBlock]
  change (((gates w q z A i ops fit).map Op.localGate).reverse.map Op.dagger).map _ = _
  simp only [List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro g _
  exact undo g

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
