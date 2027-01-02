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
open Readout.Packed (EndPin request again transform Row)
open Formula (Scanned)

inductive EndMode (p : Profile) where
  | keep | mark | ask (a : Option (Cipher p))

def endRow : EndMode p → Row p w u c k
  | .keep => again
  | .mark => transform
  | .ask a => request a

def askPlan (p : Profile) (w u src j : ℕ) (a : Option (Cipher p)) :=
  let users := 2+(w+1)
  let ct := users+u
  let sel := ct+Source.latchWidth p
  if j < users then Formula.bit (formulaGates p) (decide (j = 1)) else
  if j < ct then Formula.leaf (formulaGates p) (src+Accept.userOffset w (j-users)) else
  if j < sel then Accept.rawLatch p w u src (j-ct) a else Accept.selection p w u src (j-sel) false

theorem askPlan_eq (c k src : ℕ) (j : EndPin p w u) (a : Option (Cipher p)) :
    askPlan p w u src (Rank.position j) a =
      plan p (Device.consecutive src) (request (c:=c) (k:=k) a (.answer j)) := by
  unfold askPlan
  dsimp only
  rcases j with j|j|j|j|j <;> simp only [Rank.position_inr,Rank.position_inl,Rank.position_fin,
    Fintype.card_fin,Accept.latch_card]
  · erw [ite_eq_left (by omega : j.val < 2+(w+1))]
    simp only [request,plan,Fin.ext_iff]
    rfl
  · rw [ite_eq_left (by omega),decide_eq_false (by omega)]
    rfl
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),
      show 2+(w+1+j.val)-(2+(w+1)) = j.val by omega]
    exact Accept.users_eq p w u c k src j
  · have hj := Rank.position_lt j
    rw [Accept.latch_card] at hj
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show 2+(w+1+(u+Rank.position j))-(2+(w+1)+u) = Rank.position j by omega]
    exact Accept.rawLatch_eq w u c k src a j
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show 2+(w+1+(u+(Source.latchWidth p+j.val)))-(2+(w+1)+u+Source.latchWidth p) = j.val by omega]
    exact Accept.sel_eq w u c k src j

def endPlan (p : Profile) (w u c k src j : ℕ) (mode : EndMode p) :=
  let base := answerPos p w u c k
  if j < base then Formula.bit (formulaGates p) false else
  match mode with
  | .keep => Formula.leaf (formulaGates p) (src+(answerPos p w u c (k+1)+(j-base)))
  | .mark => Formula.bit (formulaGates p) (decide (j-base = 0))
  | .ask a => askPlan p w u src (j-base) a

theorem onAnswer (src : ℕ) (mode : EndMode p) (j : EndPin p w u) :
    endPlan p w u c k src (Rank.position (WireBit.answer (k:=k) (c:=c) j)) mode =
      plan p (Device.consecutive src) (endRow mode (WireBit.answer (c:=c) (k:=k) j)) := by
  rw [answer_eq,endPlan.eq_def]
  dsimp only
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
  cases mode with
  | ask a => exact askPlan_eq c k src j a
  | keep =>
    rw [endRow,again,plan,Device.consecutive,answer_eq]
  | mark =>
    rcases j with j|j|j|j|j
    · change Formula.bit _ (decide (j.val=0)) = Formula.bit _ (decide (j=0))
      simp only [Fin.ext_iff,Fin.val_zero]
    all_goals simp [endRow,transform,Readout.Packed.frozen,Readout.Packed.endBit,plan]

theorem endPlan_eq (src : ℕ) (mode : EndMode p) (b : WireBit p w u c k) :
    endPlan p w u c k src (Rank.position b) mode =
      plan p (Device.consecutive src) (endRow mode b) := by
  by_cases h : ∃ j, b = .answer j
  · obtain ⟨j,rfl⟩ := h
    exact onAnswer src mode j
  have le : Rank.position b < answerPos p w u c k := by
    rw [loc]
    cases b with
    | answer j => exact (h ⟨j,rfl⟩).elim
    | reg a =>
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Compact.index p w u a).isLt 1)
        (by unfold answerPos numberPos beforePos;omega)
    | tag a b =>
      have t := Rank.position_lt (a,b)
      rw [tagsWidth_eq] at t
      change 1 + (Fintype.card (Fin (Compact.wires p w u)) + Rank.position (a,b)) < _
      rw [Fintype.card_fin]
      unfold answerPos numberPos beforePos
      omega
    | number j | issued j =>
      have t := Rank.position_lt j
      simp only [Fintype.card_prod,Fintype.card_fin] at t
      rw [← loc]
      first | rw [num_eq] | rw [issued_eq]
      unfold answerPos
      omega
    | before j =>
      rw [← loc,before_eq]
      unfold answerPos numberPos
      omega
    | last =>
      simp only [Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_inr,Rank.position_inl,
        Rank.position_unit,Fintype.card_fin,Fintype.card_unit,tagsWidth_eq]
      unfold answerPos numberPos beforePos
      omega
    | on =>
      change 0 < _
      unfold answerPos numberPos beforePos
      omega
  rw [endPlan.eq_def]
  dsimp only
  rw [ite_eq_left le]
  cases b with
  | answer j => exact (h ⟨j,rfl⟩).elim
  | _ => cases mode <;> rfl

def askRead (src : Counter In d s) (idx : Counter In d v) (a : Option (Cipher x.p)) :
    Scanned In d Z (fun i z r => askPlan x.p (x.w i) (x.u i) (s i z r) (v i z r) a) := by
  let users := Address.number x d (2+(Expr.w+1))
  let ct := users.add (Address.number x d Expr.u)
  let sel := ct.add (Address.number x d Expr.latch)
  unfold askPlan
  dsimp only
  exact Accept.under x idx users (Scanned.bit G (Read.same idx (Counter.const 1)))
    (Accept.under x idx ct (Scanned.leaf G (src.add (Accept.usr x (idx.sub users))))
    (Accept.under x idx sel (Accept.readLatch x src (idx.sub ct) a)
      (Accept.readSelection x src (idx.sub sel) false)))

def endRead (src : Counter In d s) (idx : Counter In d v) (n : Counter In d l)
    (mode : EndMode x.p) : Scanned In d Z (fun i z r =>
      endPlan x.p (x.w i) (x.u i) (x.c i) (l i z r) (s i z r) (v i z r) mode) := by
  let base := answerBase x n
  let b := idx.sub base
  unfold endPlan
  dsimp only
  refine Accept.under x idx base (Scanned.bit G (Read.const false)) ?_
  cases mode with
  | keep => exact Scanned.leaf G (src.add ((answerBase x (plus x n)).add b))
  | mark => exact Scanned.bit G (Read.same b (Counter.const 0))
  | ask a => exact askRead x src b a

def endItem (src : Counter In d s) (idx : Counter In d v) (n : Counter In d l)
    (mode : EndMode x.p) := Item.ofScan (endRead x src idx n mode)

theorem endItem_eq (src : Counter In d s) (idx : Counter In d v) (n : Counter In d l)
    (mode : EndMode x.p) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b) :
    (endItem x src idx n mode).val i z r = plan x.p (Device.consecutive (s i z r)) (endRow mode b) :=
  by
    change endPlan x.p (x.w i) (x.u i) (x.c i) (l i z r) (s i z r) (v i z r) mode = _
    rw [hj]
    exact endPlan_eq (s i z r) mode b
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
