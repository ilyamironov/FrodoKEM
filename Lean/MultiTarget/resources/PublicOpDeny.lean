import PublicOpPlace
import PublicOpAcceptRead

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
open Readout.Packed (deniedGate different payload)
open Joint.Switch.Focus (plan_disj)
open Formula (Scanned)
open Source (Position latchWidth)

def diffPlan (p : Profile) (w u src b : ℕ) (a : Option (Cipher p)) (ct : Cipher p) :=
  Formula.lut (formulaGates p) (fun v _ _ => decide (v = !Accept.literal ct b))
    (Accept.rawLatch p w u src b a) (Formula.bit (formulaGates p) false)
    (Formula.bit (formulaGates p) false)

theorem diffPlan_eq (w u c k src : ℕ) (j : Fin (latchWidth p)) (a : Option (Cipher p))
    (ct : Cipher p) :
    diffPlan p w u src j.val a ct =
      plan p (Device.consecutive src) (Readout.eqBit
        (payload (w:=w) (u:=u) (c:=c) (k:=k+1) a ((Compact.position p).symm j))
        (!Source.fill ct ((Compact.position p).symm j))) := by
  let t := (Compact.position p).symm j
  have ht : j.val = Rank.position t := by rw [← Accept.compact_pos];simp [t]
  unfold diffPlan
  rw [ht,Accept.literal_eq,Accept.rawLatch_eq w u c k]
  rfl

def compareAt (src : Counter In d s) (idx : Counter In d v) (bit : Counter In d h)
    (a : Option (Cipher x.p)) :
    Scanned In d Z (fun i z r => diffPlan x.p (x.w i) (x.u i) (s i z r) (h i z r) a
      (rowValue (slotVal z (v i z r))).1) :=
  let off := Scanned.bit G (zero:=Z) (Read.const (input:=In) (d:=d) false)
  let b := readValue (Option (Position x.p)) (bit.add (Counter.const 1))
  let test := ((slotRead x idx).pair b).map (fun v (t _ _ : Bool) =>
    decide (t = !(v.2.elim false (Source.fill v.1.1))))
  Scanned.lut G test (Accept.readLatch x src bit a) off off

def compareItem (src : Counter In d s) (idx : Counter In d v) (a : Option (Cipher x.p)) :=
  Item.vector G (Address.number x d Expr.latch)
    (Item.ofScan (compareAt x src.weaken.weaken idx.weaken.weaken (cur x d) a))

theorem compare_eq (src : Counter In d s) (idx : Counter In d v) (a : Option (Cipher x.p))
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (k : ℕ)
    (j : Readout.Slot (x.u i) (x.c i)) (hj : v i z r = Rank.position j) :
    (compareItem x src idx a).val i z r = plan x.p (Device.consecutive (s i z r))
      (different (w:=x.w i) (u:=x.u i) (c:=x.c i) (k:=k+1) a (rows z j).1) := by
  rw [different,plan_disj,List.finRange,List.map_ofFn]
  change Formula.disj G (List.ofFn (fun b : Fin (latchWidth x.p) =>
    diffPlan x.p (x.w i) (x.u i) (s i z r) b.val a (rowValue (slotVal z (v i z r))).1)) = _
  rw [hj,slotVal_eq]
  apply congrArg (Formula.disj G)
  apply congrArg List.ofFn
  funext b
  exact diffPlan_eq _ _ _ _ _ b _ _

def rejectAt (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) (a : Option (Cipher x.p)) :=
  let flag := wireAt x src ((issuedBase x (plus x n)).add idx)
  Item.lut G (Read.const (fun e f g => (e && !f) && g))
    (user x src idx) (compareItem x src idx a) flag

theorem rejectAt_eq (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) (a : Option (Cipher x.p))
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (j : Readout.Slot (x.u i) (x.c i)) (hj : v i z r = Rank.position j) :
    (rejectAt x src n idx a).val i z r = plan x.p (Device.consecutive (s i z r))
      (NormalForm.BitCircuit.Expr.lut (fun e f g => (e && !f) && g)
        (.var (WireBit.reg (w:=x.w i) (k:=l i z r+1) (c:=x.c i) (.user j.1)))
        (different a (rows z j).1) (.var (.issued j))) := by
  let flag := (issuedBase x (plus x n)).add idx
  change Formula.lut G _ ((user x src idx).val i z r) ((compareItem x src idx a).val i z r)
    ((wireAt x src flag).val i z r) = _
  rw [user_eq x src idx (l i z r+1) j hj,compare_eq x src idx a i z r (l i z r) j hj]
  rw [wire_eq x src flag (WireBit.issued (p:=x.p) (w:=x.w i) (k:=l i z r+1) j)
    (by rw [issued_eq,← hj];rfl)]
  rfl

def deny (src : Counter In d s) (n : Counter In d l) (a : Option (Cipher x.p)) :=
  Item.vector G (Address.number x d (Expr.u*Expr.c))
    (rejectAt x src.weaken.weaken n.weaken.weaken (cur x d) a)

theorem deny_eq (src : Counter In d s) (n : Counter In d l) (a : Option (Cipher x.p))
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) :
    (deny x src n a).val i z r = plan x.p (Device.consecutive (s i z r))
      (deniedGate (w:=x.w i) (k:=l i z r+1) (rows z) a) := by
  unfold deny deniedGate
  refine slot_eq x _ i z r _ ?_
  intro j
  exact rejectAt_eq x src.weaken.weaken n.weaken.weaken (cur x d) a i z
    (_::Rank.position j::r) j rfl
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
