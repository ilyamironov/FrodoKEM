import PublicOpSlot
import ReaderGuardFold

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
open NormalForm.BitCircuit (Expr)
open Joint.Switch.Focus (plan_anyOf plan_disj)
open Readout (disj slots)
open Readout.Packed (Mux)
variable {I : Type} {wire : I → ℕ}
variable {i : ℕ} {z : Packet x.p (x.u i) (x.c i)} {r : List ℕ}

def mux (a b c : Item In d Z) :=
  Item.lut G (Read.const (fun x y z => if x then y else z)) a b c

theorem mux_eq {a b c : Item In d Z} {A B C : NormalForm.BitCircuit.Expr I}
    (ha : a.val i z r = plan x.p wire A) (hb : b.val i z r = plan x.p wire B)
    (hc : c.val i z r = plan x.p wire C) :
    (mux x a b c).val i z r = plan x.p wire (Mux A B C) := by
  change Formula.lut G _ (a.val i z r) (b.val i z r) (c.val i z r) = _
  rw [ha,hb,hc]
  rfl

def one (b : Bool) : Item In d Z := Item.bit G (Read.const b)
def wireAt (src : Counter In d s) (off : Counter In d v) : Item In d Z :=
  Item.leaf G (src.add off)

theorem wire_eq {J : Type} [Fintype J] [Rank J] (src : Counter In d s) (off : Counter In d v)
    (j : J) (hj : v i z r = Rank.position j) :
    (wireAt x src off).val i z r = plan x.p (Device.consecutive (s i z r)) (.var j) := by
  change Formula.leaf G (s i z r+v i z r) = _
  rw [hj]
  rfl

def onReg (src : Counter In d s) : Item In d Z := wireAt x src (Counter.const 0)
def skipPos := 1+(Expr.w+1+(Expr.w+1+(Expr.w+1+(Expr.u+(Expr.reply+0)))))
def skipReg (src : Counter In d s) := wireAt x src (Address.number x d skipPos)
def userPos := 1+(Expr.w+1+(Expr.w+1+(Expr.w+1)))
def user (src : Counter In d s) (idx : Counter In d v) :=
  wireAt x src ((Address.number x d userPos).add (idx.div (Address.number x d Expr.c)))

theorem user_eq (src : Counter In d s) (idx : Counter In d v) (k : ℕ)
    (a : Readout.Slot (x.u i) (x.c i)) (hj : v i z r = Rank.position a) :
    (user x src idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (.var (WireBit.reg (p:=x.p) (c:=x.c i) (k:=k) (w:=x.w i) (.user a.1))) := by
  refine wire_eq x src _ _ ?_
  have h := (split_rank a.1 a.2).1
  rw [Fintype.card_fin] at h
  change 1+(x.w i+1+(x.w i+1+(x.w i+1))) + v i z r / x.c i =
    1+(x.w i+1+(x.w i+1+(x.w i+1+a.1.val)))
  rw [hj,h,Rank.position_fin]
  omega

def beforeBase (n : Counter In d l) :=
  (Address.number x d tagBase).add (tagsCounter x n)
def numberBase (n : Counter In d l) :=
  ((beforeBase x n).add (n.add (Counter.const 1))).add (Counter.const 1)
def issuedBase (n : Counter In d l) :=
  (numberBase x n).add (Address.number x d (Expr.u*Expr.c))
def answerBase (n : Counter In d l) :=
  (issuedBase x n).add (Address.number x d (Expr.u*Expr.c))

def beforePos (p : Profile) (w u k : ℕ) := 1+Compact.wires p w u+tagsWidth p k
def numberPos (p : Profile) (w u k : ℕ) := beforePos p w u k+(k+1)+1
def answerPos (p : Profile) (w u c k : ℕ) := numberPos p w u k+u*c+u*c

theorem loc (b : WireBit p w u c k) : Rank.position b =
    Rank.position (Readout.Packed.bankMap p w u c k b) := rfl

theorem before_eq (j : Fin (k+1)) :
    Rank.position (WireBit.before (p:=p) (w:=w) (u:=u) (c:=c) j) =
      beforePos p w u k + j.val := by
  rw [loc]
  simp only [Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_fin,Rank.position_inr,
    Rank.position_inl,Fintype.card_unit,Fintype.card_fin,tagsWidth_eq,beforePos,Nat.add_assoc]

theorem num_eq (j : Readout.Slot u c) :
    Rank.position (WireBit.number (p:=p) (w:=w) (k:=k) j) =
      numberPos p w u k + Rank.position j := by
  rw [loc]
  simp only [Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_inr,Rank.position_inl,
    Fintype.card_unit,Fintype.card_fin,tagsWidth_eq,beforePos,numberPos,Nat.add_assoc]

theorem issued_eq (j : Readout.Slot u c) :
    Rank.position (WireBit.issued (p:=p) (w:=w) (k:=k) j) =
      numberPos p w u k + u*c + Rank.position j := by
  rw [loc]
  simp only [Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_inr,Rank.position_inl,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,tagsWidth,TagPin,Readout.Packed.AddrPin,Fintype.card_sum,beforePos,numberPos,Nat.add_assoc]

theorem answer_eq (j : Readout.Packed.EndPin p w u) :
    Rank.position (WireBit.answer (c:=c) (k:=k) j) =
      answerPos p w u c k + Rank.position j := by
  rw [loc]
  simp only [Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_inr,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,tagsWidth,TagPin,Readout.Packed.AddrPin,Fintype.card_sum,beforePos,numberPos,answerPos,Nat.add_assoc]

def plus (n : Counter In d l) := n.add (Counter.const 1)
def cur (d : ℕ) := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩

theorem slot_eq (body : Item In (d+2) Z) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (F : Readout.Slot (x.u i) (x.c i) → NormalForm.BitCircuit.Expr I)
    (he : ∀ j, body.val i z ((Fintype.card (Readout.Slot (x.u i) (x.c i))-1-Rank.position j)
      ::Rank.position j::r) = plan x.p wire (F j)) :
    (Item.vector G (Address.number x d (Expr.u*Expr.c)) body).val i z r =
      plan x.p wire (disj F (Readout.slots (x.u i) (x.c i))) := by
  rw [Readout.slots,Joint.Switch.Focus.Guard.slot_order,plan_disj,Rank.ordered,List.map_ofFn]
  exact Item.vector_rank G (Address.number x d (Expr.u*Expr.c)) body i z r (fun j => plan x.p wire (F j))
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];rfl) he
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
