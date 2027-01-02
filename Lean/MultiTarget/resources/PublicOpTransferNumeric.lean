import PublicOpTransferState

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
variable [NeZero u] [NeZero c]
def numeric (w k s : ℕ) (z : Packet p u c) (j : ℕ) (cur : Formula.Plan (Token p))
    (shift : Fin 3) (probe : Bool) (f : Option ℕ) :=
  let g := formulaGates p
  if j < 1 then Formula.bit g true else
  if j < 1 + Compact.wires p w u then cur else
  if j < before p w u k then Formula.leaf g (s + (j + Fintype.card (TagPin p) * shift.val)) else
  if j < before p w u k + (k+1) then
    Formula.leaf g (s + (j + displacement p + (if probe then 1 else 0))) else
  if j < number p w u k then feed p s j else
  if j < issued p w u c k then nextNum p c (j-number p w u k) f (feed p s j) else
  if j < issued p w u c k + u*c then nextIssued z (j-issued p w u c k) f (feed p s j)
    else Formula.bit g false

variable (s : ℕ) (z : Packet p u c) (op : Opcode p) (a : Option (Reply p)) (shift : Fin 3)
    (probe : Bool) (slot : Option (Readout.Slot u c))
local notation "D" => Device.consecutive (J:=WireBit p w u c (k+1)) s
local notation "T" => transfer (w:=w) (k:=k) (rows z) op a shift probe slot

theorem before_rank (i : Fin (k+1)) :
    Rank.position (WireBit.before (p:=p) (w:=w) (u:=u) (c:=c) i) = before p w u k + i.val := by
  rw [loc,before]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inl,Rank.position_inr,Rank.position_fin,
    Fintype.card_unit,Fintype.card_fin,tagsWidth_eq,Nat.add_assoc]

theorem last_rank :
    Rank.position (WireBit.last : WireBit p w u c k) = before p w u k + (k+1) := by
  rw [loc,before]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inl,Rank.position_inr,Rank.position_unit,
    Fintype.card_unit,Fintype.card_fin,tagsWidth_eq,Nat.add_assoc,Nat.add_zero]

theorem answer_rank (i : Readout.Packed.EndPin p w u) :
    Rank.position (WireBit.answer (c:=c) (k:=k) i) = issued p w u c k + u*c + Rank.position i := by
  rw [loc,issued,number,before,tags_eq]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inr,
    Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,Nat.add_assoc]

theorem tag_rank (i : Fin (2*k+2)) (j : TagPin p) :
    Rank.position (WireBit.tag (w:=w) (u:=u) (c:=c) i j) = 1 + Compact.wires p w u + Rank.position (i,j) := by
  rw [loc]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inl,Rank.position_inr,
    Fintype.card_unit,Fintype.card_fin,Nat.add_assoc]

theorem numeric_eq (j : ℕ) (cur : Formula.Plan (Token p)) (b : WireBit p w u c k)
    (hj : j = Rank.position b)
    (hc : ∀ t, j-1 = (Compact.index p w u t).val → cur = plan p D (cursor op a t)) :
    numeric w k s z j cur shift probe (slot.map Rank.position) = plan p D (T b) := by
  have h₁ : 1 + Compact.wires p w u ≤ before p w u k := Nat.le_add_right _ _
  have h₂ : number p w u k = before p w u k + (k+1) + 1 := rfl
  have h₃ : issued p w u c k = number p w u k + u*c := rfl
  unfold numeric
  dsimp only
  cases b with
  | on =>
    change j = 0 at hj
    erw [ite_eq_left (by omega)]
    rfl
  | reg b =>
    change j = 1+(Compact.index p w u b).val at hj
    have h := (Compact.index p w u b).isLt
    erw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact hc b (by omega)
  | tag i t =>
    rw [tag_rank] at hj
    have h := Rank.position_lt (i,t)
    rw [tagsWidth_eq] at h
    have e : before p w u k = 1 + Compact.wires p w u + tagsWidth p k := rfl
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Source.Adaptive.Readout.Packed.transfer,plan,Device.consecutive,tag_rank,
      Rank.position_pair,Rank.position_fin,bump, Nat.mul_add,hj]
    exact congrArg (Formula.leaf (formulaGates p)) (by omega)
  | before i =>
    rw [before_rank] at hj
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    cases probe <;>
      simp only [Source.Adaptive.Readout.Packed.transfer,plan,Device.consecutive,before_rank,
        before_succ,Bool.false_eq_true,ite_false,ite_true,Fin.val_succ,Fin.val_castSucc] <;>
      exact congrArg (Formula.leaf (formulaGates p)) (by omega)
  | last =>
    rw [last_rank] at hj
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [Source.Adaptive.Readout.Packed.transfer,plan,Device.consecutive,last_rank,before_succ,feed]
    exact congrArg (Formula.leaf (formulaGates p)) (by omega)
  | number i =>
    rw [number_rank] at hj
    have h := Rank.position_lt i
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [hj,Nat.add_sub_cancel_left]
    exact nextNum_eq s z op a shift probe slot i
  | issued i =>
    rw [issued_rank] at hj
    have h := Rank.position_lt i
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [hj,Nat.add_sub_cancel_left]
    exact nextIssued_eq s z op a shift probe slot i
  | answer t =>
    rw [answer_rank] at hj
    erw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
