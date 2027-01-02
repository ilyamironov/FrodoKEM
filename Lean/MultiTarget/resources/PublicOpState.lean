import PublicOpIssue
import PublicOpAnswer
import PublicOpLayer
import PublicOpAccept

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
open Readout.Packed (row active lane submit observe tag stay)
open Source (Opcode idle decapBits Reply)
variable (src : Counter (PacketBits x.p x.u x.c) d s) (n : Counter (PacketBits x.p x.u x.c) d l)
    (idx : Counter (PacketBits x.p x.u x.c) d v) (op : Opcode x.p)

def transfer (y : Option (Reply x.p)) (shift : Fin 3) (probe : Bool) : Item In d Z :=
  transferIdle x src idx n op (Read.const y) shift probe
def bitTag (a b : ℕ) : Item In d Z := Item.ofScan (Accept.readTag x src a b)
def probeFlag := wireAt x src (beforeBase x (plus x n))
def observeItem : Item In d Z :=
  mux x (bitTag x src 0 0) (transfer x src n idx op (some (false,(idle x.p).2)) 1 false)
    (mux x (bitTag x src 0 1) (transfer x src n idx op (some (true,(idle x.p).2)) 1 false)
      (one x false))
def transformItem : Item In d Z :=
  mux x (probeFlag x src n) (endItem x src idx n .mark)
    (transfer x src n idx op (some (idle x.p)) 0 true)
def sendItem (a : Option (Cipher x.p)) : Item In d Z :=
  mux x (deny x src n a) (transfer x src n idx op (some (false,decapBits none)) 0 false)
    (mux x (bitTag x src 0 2) (mux x (probeFlag x src n) (endItem x src idx n (.ask a))
      (mux x (bitTag x src 1 3) (transfer x src n idx op none 2 true) (one x false))) (one x false))

def activeItem : Item In d Z :=
  match op with
  | .challenge => challengeItem x src n idx op
  | .observe => observeItem x src n idx op
  | .transform => transformItem x src n idx op
  | .decap ct => sendItem x src n idx op (some ct)
  | .submit => sendItem x src n idx op none
  | _ => transfer x src n idx op (some (idle x.p)) 0 false

def stateItem : Item In d Z :=
  mux x (onReg x src)
    (mux x (skipReg x src) (transfer x src n idx op (some (idle x.p)) 0 false)
      (activeItem x src n idx op)) (endItem x src idx n .keep)

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b)
local notation "S" => Device.consecutive (s i z r)

theorem test_eq (k : ℕ) (a : Fin (2*(k+1)+2)) (j : Fin 4) :
    (bitTag x src a.val j.val).val i z r = plan x.p S
      (.var (WireBit.tag (p:=x.p) (w:=x.w i) (u:=x.u i) (c:=x.c i) (k:=k+1) a (.inl j))) :=
  Accept.tag_eq x.p (x.w i) (x.u i) (x.c i) k (s i z r) a j

theorem probeFlag_eq :
    (probeFlag x src n).val i z r = plan x.p S (.var
      (WireBit.before (p:=x.p) (w:=x.w i) (u:=x.u i) (c:=x.c i) (k:=l i z r+1) 0)) := by
  refine wire_eq x src (beforeBase x (plus x n)) _ ?_
  rw [before_eq,Fin.val_zero,Nat.add_zero]
  rfl

include hr hj in
theorem transfer_eq (y : Option (Reply x.p)) (shift : Fin 3) (probe : Bool) :
    (transfer x src n idx op y shift probe).val i z r =
      plan x.p S (Readout.Packed.transfer (rows z) op y shift probe none b) :=
  transferIdle_eq x src idx n op (Read.const y) shift probe i z r hr b hj

include hr hj in
theorem observe_eq :
    (observeItem x src n idx op).val i z r = plan x.p S (observe (rows z) op b) := by
  have e := transfer_eq x src n idx op i z r hr b hj
  have t := test_eq x src i z r (l i z r)
  exact mux_eq x (t 0 0) (e _ 1 false) (mux_eq x (t 0 1) (e _ 1 false) rfl)

include hr hj in
theorem transform_eq :
    (transformItem x src n idx op).val i z r = plan x.p S (lane (rows z) op b) := by
  exact mux_eq x (probeFlag_eq x src n i z r) (endItem_eq x src idx n .mark i z r b hj)
    (transfer_eq x src n idx op i z r hr b hj (some (idle x.p)) 0 true)

include hr hj in
theorem send_eq (a : Option (Cipher x.p)) :
    (sendItem x src n idx op a).val i z r = plan x.p S (submit (rows z) op a b) := by
  have e := transfer_eq x src n idx op i z r hr b hj
  have t := test_eq x src i z r (l i z r)
  unfold sendItem submit
  refine mux_eq x (deny_eq x src n a i z r) (e _ 0 false) (mux_eq x (t 0 2) ?_ rfl)
  exact mux_eq x (probeFlag_eq x src n i z r) (endItem_eq x src idx n (.ask a) i z r b hj)
    (mux_eq x (t 1 3) (e none 2 true) rfl)

include hr hj in
theorem active_eq :
    (activeItem x src n idx op).val i z r = plan x.p S (active (rows z) op b) := by
  have keep := fun o => transfer_eq x src n idx o i z r hr b hj (some (idle x.p)) 0 false
  cases op with
  | challenge => exact challenge_eq x src n idx .challenge i z r hr b hj
  | observe => exact observe_eq x src n idx .observe i z r hr b hj
  | transform => exact transform_eq x src n idx .transform i z r hr b hj
  | decap ct => exact send_eq x src n idx (.decap ct) i z r hr b hj (some ct)
  | submit => exact send_eq x src n idx .submit i z r hr b hj none
  | _ => exact keep _

include hr hj in
theorem state_eq :
    (stateItem x src n idx op).val i z r = plan x.p S (row (rows z) op b) := by
  unfold stateItem row
  refine mux_eq x ?_ (mux_eq x ?_ ?_ (active_eq x src n idx op i z r hr b hj))
    (endItem_eq x src idx n .keep i z r b hj)
  · exact wire_eq x src (Counter.const 0) _ rfl
  · exact wire_eq x src (Address.number x d skipPos) _ rfl
  · exact transfer_eq x src n idx op i z r hr b hj (some (idle x.p)) 0 false

def stateRows (d : ℕ) (o : Opcode x.p) : StateRows x d o where
  item src n idx := stateItem x src n idx o
  correct src n idx i z r hr b hj := state_eq x src n idx o i z r hr b hj
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
