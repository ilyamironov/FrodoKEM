import PublicOpAccept
import PublicOpRegular
import PublicOpChannel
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
open Readout.Packed.Tick (Channel routeBit requestGate)
open Readout.Pulse (Time phase)
variable (src : Counter (PacketBits x.p x.u x.c) d s) (n : Counter (PacketBits x.p x.u x.c) d l) (idx : Counter (PacketBits x.p x.u x.c) d v)
    (time : Counter (PacketBits x.p x.u x.c) d h)

def carry : Item In d Z := Item.bit (zero:=Z) G (Reg.carryRead x idx time 0 0 false)

def requestItem (a : Option (Cipher x.p)) : Item In d Z :=
  mux x (deny x src n a) (carry x idx time) (acceptItem x src idx time a)

def action (op : Source.Opcode x.p) : Item In d Z :=
  match op with
  | .observe => watchItem x src idx time
  | .decap ct => requestItem x src n idx time (some ct)
  | .submit => requestItem x src n idx time none
  | .load b =>
    let off := Accept.usr x ((Address.number x d Expr.u).add (Counter.const b.val))
    mux x (wireAt x src off) (regularItem x src idx time op) (carry x idx time)
  | _ => regularItem x src idx time op

def dispatchItem (op : Source.Opcode x.p) : Item In d Z :=
  mux x (skipReg x src) (carry x idx time) (action x src n idx time op)

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Time (4*x.q i)) (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t)

include hj ht in
theorem carry_eq (k : ℕ) :
    (carry x idx time).val i z r = plan x.p (Device.consecutive (s i z r))
      (Readout.Packed.Tick.const (c:=x.c i) (k:=k)
        t.2.2.val (.inr (phase t.1,t.2.1.val,0)) j) := by
  change Formula.bit G (Reg.carry (4*x.q i) (v i z r) (h i z r) 0 0 false) = _
  rw [hj,ht,Reg.carry_eq]
  rfl

include hr hj ht in
theorem request_eq (a : Option (Cipher x.p)) :
    (requestItem x src n idx time a).val i z r = plan x.p (Device.consecutive (s i z r))
      (requestGate (k:=l i z r) (rows z) a t.2.2.val (phase t.1) j t.2.1.val) := by
  refine mux_eq x (deny_eq x src n a i z r) ?_ ?_
  · exact carry_eq x (s:=s) idx time i z r j t hj ht _
  exact acceptItem_eq x src idx time a i z r hr _ j t hj ht

include hr hj ht in
theorem dispatch_eq (op : Source.Opcode x.p) :
    (dispatchItem x src n idx time op).val i z r =
      plan x.p (Device.consecutive (s i z r))
        (routeBit (k:=l i z r) (rows z) t.2.2.val (phase t.1) j t.2.1.val op) := by
  have same := carry_eq x (s:=s) idx time i z r j t hj ht (l i z r)
  unfold dispatchItem routeBit
  refine mux_eq x ?_ same ?_
  · exact wire_eq x src (Address.number x d skipPos) _ rfl
  have reg := fun o => regularItem_eq x src idx time o i z r hr (l i z r) j t hj ht
  cases op with
  | observe => exact watchItem_eq x src idx time i z r hr _ j t hj ht
  | decap ct => exact request_eq x src n idx time i z r hr j t hj ht (some ct)
  | submit => exact request_eq x src n idx time i z r hr j t hj ht none
  | load b =>
    rw [action]
    refine mux_eq x ?_ (reg (.load b)) same
    exact wire_eq x src (Accept.usr x ((Address.number x d Expr.u).add (Counter.const b.val))) _ rfl
  | _ => exact reg _

def routes (d : ℕ) (op : Source.Opcode x.p) : Routes x d op where
  item src n idx time := dispatchItem x src n idx time op
  correct src n idx time i z r hr j t hj ht :=
    dispatch_eq x src n idx time i z r hr j t hj ht op
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
