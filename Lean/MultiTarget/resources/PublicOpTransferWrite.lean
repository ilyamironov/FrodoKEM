import PublicOpTransferNumeric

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
variable (shift : Fin 3) (probe : Bool) (fresh : Option (Counter (PacketBits x.p x.u x.c) d fw))
    [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)

def value := fresh.map (fun _ => fw i z r)

def updateNum (old : Item In d Z) : Item In d Z :=
  match fresh with
  | none => old
  | some j =>
    let cap := Address.number x d Expr.c
    let same := Read.same (idx.div cap) (j.div cap)
    let next := Read.same ((j.mod cap).add (Counter.const 1)) (idx.mod cap)
    Item.choose same (Item.bit G next) old

def updateIssue (old : Item In d Z) : Item In d Z :=
  match fresh with
  | none => old
  | some j =>
    Item.either G (Item.bit G (equalSlot x j idx)) old

theorem updateNum_eq (old : Item In d Z) :
    (updateNum x idx fresh old).val i z r =
      nextNum x.p (x.c i) (v i z r) (value x fresh i z r) (old.val i z r) := by
  cases fresh with
  | none => rfl
  | some j =>
    change (if decide (v i z r/(x.c i) = fw i z r/(x.c i)) then
      Formula.bit G (decide (fw i z r%(x.c i)+1 = v i z r%(x.c i))) else old.val i z r) =
        nextNum x.p (x.c i) (v i z r) (some (fw i z r)) _
    simp only [decide_eq_true_eq,nextNum]

theorem updateIssue_eq (old : Item In d Z) :
    (updateIssue x idx fresh old).val i z r =
      nextIssued z (v i z r) (value x fresh i z r) (old.val i z r) := by
  cases fresh <;> rfl

def writeItem (cur : Item In d Z) : Item In d Z :=
  let one := Counter.const (input:=In) (d:=d) 1
  let base := Address.number x d tagBase
  let prev := base.add (tagsCounter x sizeCmd)
  let mark := prev.add (sizeCmd.add one)
  let num := mark.add one
  let slots := Address.number x d (Expr.u*Expr.c)
  let bank := num.add slots
  let last := bank.add slots
  let high := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) true)
  let low := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) false)
  let moved := Item.leaf (zero:=Z) G (src.add
    (idx.add (Counter.const (Fintype.card (TagPin x.p)*shift.val))))
  let shifted := idx.add (Counter.const (displacement x.p))
  let earlier := Item.leaf (zero:=Z) G (src.add (shifted.add (Counter.const (if probe then 1 else 0))))
  let old := Item.leaf (zero:=Z) G (src.add (shifted.add one))
  let is := Item.choose (Read.lt idx last) (updateIssue x (idx.sub bank) fresh old) low
  let count := Item.choose (Read.lt idx bank) (updateNum x (idx.sub num) fresh old) is
  let hold := Item.choose (Read.lt idx num) old count
  let scan := Item.choose (Read.lt idx mark) earlier hold
  let tags := Item.choose (Read.lt idx prev) moved scan
  Item.choose (Read.lt idx one) high (Item.choose (Read.lt idx base) cur tags)

local notation "S" => s i z r
local notation "J" => v i z r
local notation "L" => l i z r
local notation "W" => x.w i
local notation "U" => x.u i
local notation "C" => x.c i

theorem writeItem_eq (cur : Item In d Z) :
    (writeItem x src idx sizeCmd shift probe fresh cur).val i z r =
      numeric W L S z J (cur.val i z r) shift probe (value x fresh i z r) := by
  let num := (Address.number x d tagBase).add (tagsCounter x sizeCmd)
  let start := (num.add (sizeCmd.add (Counter.const 1))).add (Counter.const 1)
  let issue := start.add (Address.number x d (Expr.u*Expr.c))
  let old := Item.leaf (zero:=Z) G (src.add
    ((idx.add (Counter.const (displacement x.p))).add (Counter.const 1)))
  change (if decide (J < 1) then Formula.bit G true else
    if decide (J < 1+Compact.wires x.p W U) then cur.val i z r else
    if decide (J < before x.p W U L) then
      Formula.leaf G (S + (J + Fintype.card (TagPin x.p) * shift.val)) else
    if decide (J < before x.p W U L + (L+1)) then
      Formula.leaf G (S + (J + displacement x.p + (if probe then 1 else 0))) else
    if decide (J < number x.p W U L) then feed x.p S J else
    if decide (J < issued x.p W U C L) then (updateNum x (idx.sub start) fresh old).val i z r else
    if decide (J < issued x.p W U C L + U*C) then (updateIssue x (idx.sub issue) fresh old).val i z r
      else Formula.bit G false) = _
  rw [updateNum_eq,updateIssue_eq]
  simp only [decide_eq_true_eq]
  rfl
end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
