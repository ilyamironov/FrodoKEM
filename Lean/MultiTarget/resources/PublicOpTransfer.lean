import PublicOpTransferCursor
import PublicOpTransferWrite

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
variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v l fw : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    {ys : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Option (Reply x.p)}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (sizeCmd : Counter (PacketBits x.p x.u x.c) d l)
    (op : Opcode x.p) (y : Read (PacketBits x.p x.u x.c) d ys)
variable (shift : Fin 3) (probe : Bool) (fresh : Option (Counter (PacketBits x.p x.u x.c) d fw))
    [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)

/-- Read a single formula of a packed opcode transfer, including the
reply and probe updates and the optional challenge slot. -/
def transferItem : Item In d Z :=
  Transfer.writeItem x src idx sizeCmd shift probe fresh
    (Transfer.cursorItem x src (idx.sub (Counter.const 1)) op y)

theorem transferItem_eq (_hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b)
    (slot : Option (Readout.Slot (x.u i) (x.c i)))
    (hslot : match fresh,slot with
      | none,none => True
      | some _,some j => fw i z r = Rank.position j
      | _,_ => False) :
    (transferItem x src idx sizeCmd op y shift probe fresh).val i z r =
      plan x.p (Device.consecutive (s i z r)) (transfer (rows z) op (ys i z r) shift probe slot b) := by
  have e : Transfer.value x fresh i z r = slot.map Rank.position := by
    cases fresh <;> cases slot <;> simp only [Transfer.value,Option.map_none,Option.map_some,
      Option.some.injEq] at *
    assumption
  rw [transferItem,Transfer.writeItem_eq,e]
  apply Transfer.numeric_eq (s i z r) z op (ys i z r) shift probe slot (v i z r) _ b hj
  exact Transfer.cursorItem_eq x src (idx.sub (Counter.const 1)) op y i z r (l i z r)

def transferIdle : Item In d Z :=
  transferItem x src idx sizeCmd op y shift probe (fw:=fun _ _ _ => 0) none

theorem transferIdle_eq (hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b) :
    (transferIdle x src idx sizeCmd op y shift probe).val i z r =
      plan x.p (Device.consecutive (s i z r)) (transfer (rows z) op (ys i z r) shift probe none b) :=
  transferItem_eq x src idx sizeCmd op y shift probe (fw:=fun _ _ _ => 0) none i z r hr b hj none trivial

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
