import PublicOpTransfer
import PublicOpDeny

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
variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v l h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
namespace Step
open Readout.Packed (issueRow)
open Source (Opcode challengeBits Reply)
variable (src : Counter (PacketBits x.p x.u x.c) d s) (n : Counter (PacketBits x.p x.u x.c) d l)
    (idx : Counter (PacketBits x.p x.u x.c) d v) (op : Opcode x.p)
    (pos : Counter (PacketBits x.p x.u x.c) d h)

def issuedAnswer : Read In d (fun i z r =>
    some (false,challengeBits (rowValue (slotVal z (h i z r))))) :=
  (slotRead x pos).map (fun t => some (false,challengeBits t))

def issueItem : Item In d Z :=
  transferItem x src idx n op (issuedAnswer x pos) 0 false (some pos)

def issueAt : Item In d Z :=
  let count := wireAt x src ((numberBase x (plus x n)).add pos)
  Item.lut G (Read.const (fun a b c => a && (b && c))) (user x src pos) count
    (issueItem x src n idx op pos)

def challengeItem : Item In d Z :=
  Item.vector G (Address.number x d (Expr.u*Expr.c))
    (issueAt x src.weaken.weaken n.weaken.weaken idx.weaken.weaken op (cur x d))

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b)
    (a : Readout.Slot (x.u i) (x.c i)) (ha : h i z r = Rank.position a)

include hr hj ha in
theorem issue_eq :
    (issueItem x src n idx op pos).val i z r =
      plan x.p (Device.consecutive (s i z r)) (issueRow (rows z) op a b) := by
  rw [issueItem,transferItem_eq x src idx n op (issuedAnswer x pos) 0 false (some pos)
    i z r hr b hj (some a) ha,ha,slotVal_eq]
  rfl

include hr hj ha in
theorem issueAt_eq :
    (issueAt x src n idx op pos).val i z r =
      plan x.p (Device.consecutive (s i z r))
        (NormalForm.BitCircuit.Expr.lut (fun a b c => a && (b && c))
          (.var (.reg (.user a.1))) (.var (.number a)) (issueRow (rows z) op a b)) := by
  let off := (numberBase x (plus x n)).add pos
  change Formula.lut G _ ((user x src pos).val i z r) ((wireAt x src off).val i z r)
    ((issueItem x src n idx op pos).val i z r) = _
  rw [issue_eq x src n idx op pos i z r hr b hj a ha,user_eq x src pos (l i z r+1) a ha]
  rw [wire_eq x src off (WireBit.number (p:=x.p) (w:=x.w i) (k:=l i z r+1) a)
    (by rw [num_eq,← ha];rfl)]
  rfl

include hr hj in
theorem challenge_eq :
    (challengeItem x src n idx op).val i z r =
      plan x.p (Device.consecutive (s i z r)) (Readout.Packed.challenge (rows z) op b) := by
  unfold challengeItem Readout.Packed.challenge
  refine slot_eq x _ i z r _ ?_
  intro j
  exact issueAt_eq x src.weaken.weaken n.weaken.weaken idx.weaken.weaken op (cur x d)
    i z (_::Rank.position j::r) (by simp [hr]) b hj j rfl
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
