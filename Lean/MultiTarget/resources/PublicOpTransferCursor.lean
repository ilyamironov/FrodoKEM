import PublicOpTransferEmit
import PublicOpTransferPlan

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
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout
open Source.Adaptive.Readout.Packed (WireBit TagPin rows bankMap transfer cursor socket)
open Source.Adaptive.Readout.Hardware (Device)
open Source (Opcode Reply replyWidth latchWidth)
open Formula (Item)
namespace Transfer
variable {p : Profile} {w u c k : ℕ}
variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v l fw : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    {ys : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Option (Reply x.p)}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (sizeCmd : Counter (PacketBits x.p x.u x.c) d l)
    (op : Opcode x.p) (y : Read (PacketBits x.p x.u x.c) d ys)
variable [∀ i, NeZero (x.u i)]
variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
local notation "S" => s i z r
local notation "V" => v i z r
local notation "Y" => ys i z r
local notation "W" => x.w i
local notation "U" => x.u i

theorem cursorItem_eq
    (k : ℕ) (b : Compact.Bit x.p W U) (hj : V = (Compact.index x.p W U b).val) :
    (cursorItem x src idx op y).val i z r = plan x.p (Device.consecutive S)
      (cursor (c:=x.c i) (k:=k) op Y b) := by
  let area := zone x.p W U V
  let skip := get x.p S (3*(W+1)+U+replyWidth x.p)
  change Formula.lut G (fun (c v w : Bool) => if c then v else w) skip
    ((holdItem x src idx area).val i z r) ((revision x src idx op y area).val i z r) = _
  have skip_eq : skip = plan x.p (Device.consecutive S)
      (.var (WireBit.reg (p:=x.p) (w:=W) (u:=U) (c:=x.c i) (k:=k+1) .skip)) := by
    change _ = get x.p S (Compact.index x.p W U .skip).val
    rw [offset_eq];rfl
  have ha : area = bank b := by unfold area;rw [hj,offset_eq,zone_eq]
  rw [skip_eq,holdItem_eq,revision_eq,ha,hj,offset_eq,
    untouched_eq (c:=x.c i) (k:=k) S Y b,revised_eq (c:=x.c i) (k:=k) S Y op b]
  rfl

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
