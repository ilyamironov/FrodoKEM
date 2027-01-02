import PublicControlLayout
import PublicControlRows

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
open Expr (K)
open Readout.Packed (completeRow row device)
namespace ControlRow
variable (x : Input) [∀ i, NeZero (x.u i)] (i : ℕ)
    (z : Packet x.p (x.u i) (x.c i)) (idx : Option ℕ)
    (ops : List (Source.Opcode x.p)) (limit : ops.length ≤ x.q i)
local notation "W" => x.w i
local notation "Q" => x.q i
local notation "board" => WideRead.Board.place x.p (x.w i) (x.u i) (x.c i) (x.q i) (K x i)
local notation "N" => Loader.width x i + 1
local notation "endRow" => asLayer (detectorFinish x.p (x.w i) (x.u i) (x.c i))
local notation "target" => Address.bankEnd.eval x i
local notation "base" => controlBase.eval x i

def nextLayer [NeZero u] (w : ℕ) (z : Packet p u c) := fun k op => asLayer (detectorAdvance w z k op)

def layers := Layers.program Layers.blank
  (asLayer (detectorStart W Q (K x i) z idx ops.length)) (nextLayer W z) ops

theorem matches_tail :
    Matches x.p (N) (device (w:=W) (rows z) ops) Device.consecutive
      (Layers.replay (nextLayer W z) ops) endRow := by
  induction ops with
  | nil => exact terminal (Nat.succ_pos _) completeRow Device.consecutive
  | cons op xs ih => exact push (Nat.succ_pos _) (row (w:=W) (k:=xs.length) (rows z) op) Device.consecutive ih

def program :=
  (Readout.Packed.controller (rows z) (Physical.emptyEntry x.p W) idx (2*Q) ops).emit
    (WideRead.Board.controller board z idx ops limit) (Header x.p)

def series := Layers.run reverseTag endRow 0 target base (layers x i z idx ops)

theorem physical : (program x i z idx ops limit).map erase = series x i z idx ops := by
  have h := push (Nat.succ_pos (Loader.width x i))
    (prime (rows z) (Physical.emptyEntry x.p W) idx (2*Q) ops.length)
    (detectorSrc x.p W Q (K x i)) (matches_tail x i z ops)
  have placed := (h base target base).emit (WideRead.Board.controller board z idx ops limit)
    ⟨detectorSrc_eq W Q (K x i) z idx ops limit base, control_dst x i z idx ops limit,
      control_tmp x i z idx ops limit⟩
  rw [series,layers,Layers.program,Layers.run]
  simp only [Layers.blank,Layers.backward,List.reverse_nil,List.map_nil,
    List.nil_append,List.append_nil,Nat.add_zero]
  exact placed
end ControlRow
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
