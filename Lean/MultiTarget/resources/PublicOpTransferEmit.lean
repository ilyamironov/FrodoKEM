import PublicOpTransferItems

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
variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
local notation "S" => s i z r
local notation "V" => v i z r
local notation "Y" => ys i z r
local notation "W" => x.w i
local notation "U" => x.u i

theorem responseItem_eq :
    (responseItem x src idx y).val i z r = response x.p W U S (V-(3*(W+1)+U)) Y := by
  let j := V-(3*(W+1)+U)
  change (if (Y).isSome then Formula.bit G ((Y).elim false (fun a =>
      a.2 (valueAt (Fin (replyWidth x.p)) j))) else
    Formula.leaf G (S + (1 + (Compact.wires x.p W U +
      (4+((1+addressWidth x.p)+j) + Fintype.card (TagPin x.p)))))) = _
  cases Y <;> rfl

theorem revision_eq (b : Zone) :
    (revision x src idx op y b).val i z r = revised x.p W U S V Y op b := by
  have e : (copy x (responseItem x src idx y)).val i z r =
      mask x.p (response x.p W U S (V-(3*(W+1)+U)) Y) := by
    rw [← responseItem_eq x src idx y i z r]
    rfl
  cases op <;> cases b <;> first | exact e | rfl

theorem holdItem_eq (b : Zone) :
    (holdItem x src idx b).val i z r = untouched x.p S V b := by
  cases b <;> rfl

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
