import PublicOpSlot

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

/-! A replay step shrinks the history bank by two records and the
countdown by one bit. Later registers therefore have different
addresses in the source and destination. -/
variable [NeZero u] [NeZero c]
def displacement (p : Profile) := 2 * Fintype.card (TagPin p)

def before (p : Profile) (w u k : ℕ) := 1+Compact.wires p w u+tagsWidth p k
def number (p : Profile) (w u k : ℕ) := before p w u k + (k+1) + 1
def issued (p : Profile) (w u c k : ℕ) := number p w u k + u*c

theorem tags_eq (p : Profile) (k : ℕ) :
    tagsWidth p k = (2*k+2) * Fintype.card (TagPin p) := by
  rw [← tagsWidth_eq,Fintype.card_prod,Fintype.card_fin]

theorem before_succ (p : Profile) (w u k : ℕ) :
    before p w u (k+1) = before p w u k + displacement p := by
  rw [before,before,tags_eq,tags_eq,displacement,show 2*(k+1)+2=2*k+2+2 by omega,Nat.add_mul,
      Nat.add_assoc];omega

theorem number_succ (p : Profile) (w u k : ℕ) :
    number p w u (k+1) = number p w u k + displacement p + 1 := by
  rw [number,number,before_succ];omega

theorem issued_succ (p : Profile) (w u c k : ℕ) :
    issued p w u c (k+1) = issued p w u c k + displacement p + 1 := by
  rw [issued,issued,number_succ];omega

theorem loc (b : WireBit p w u c k) :
    Rank.position b = Rank.position (bankMap p w u c k b) := rfl

theorem number_rank (i : Readout.Slot u c) :
    Rank.position (WireBit.number (p:=p) (w:=w) (k:=k) i) = number p w u k + Rank.position i := by
  rw [loc,number,before]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inl,Rank.position_inr,Fintype.card_unit,
    Fintype.card_fin,tagsWidth_eq,Nat.add_assoc]

theorem issued_rank (i : Readout.Slot u c) :
    Rank.position (WireBit.issued (p:=p) (w:=w) (k:=k) i) = issued p w u c k + Rank.position i := by
  rw [loc,issued,number,before]
  simp only [bankMap,Equiv.coe_fn_mk,Rank.position_inl,Rank.position_inr,Fintype.card_unit,
    Fintype.card_fin,Fintype.card_prod,Nat.add_assoc]
  rw [tags_eq]

local notation "G" => formulaGates p
def nextNum (p : Profile) (c j : ℕ) (f : Option ℕ) (old : Formula.Plan (Token p)) :=
  match f with
  | none => old
  | some h => if j/c = h/c then Formula.bit (formulaGates p) (decide (h%c+1 = j%c)) else old

def nextIssued (z : Packet p u c) (j : ℕ) (f : Option ℕ) (old : Formula.Plan (Token p)) :=
  match f with
  | none => old
  | some h => Formula.lut G (fun x y _ => x || y) (Formula.bit G (sameAt z h j)) old (Formula.bit G false)

def feed (p : Profile) (s j : ℕ) := Formula.leaf (formulaGates p) (s + (j+displacement p+1))

variable (s : ℕ) (z : Packet p u c) (op : Opcode p) (a : Option (Reply p)) (shift : Fin 3)
    (probe : Bool) (slot : Option (Readout.Slot u c))
local notation "D" => Device.consecutive (J:=WireBit p w u c (k+1)) s
local notation "T" => transfer (w:=w) (k:=k) (rows z) op a shift probe slot

theorem nextNum_eq (i : Readout.Slot u c) :
    nextNum p c (Rank.position i) (slot.map Rank.position)
      (feed p s (number p w u k + Rank.position i)) =
    plan p D (T (.number i)) := by
  have e : feed p s (number p w u k + Rank.position i) =
      plan p D (.var (.number i)) := by
    rw [feed,plan,Device.consecutive,number_rank,number_succ]
    exact congrArg (Formula.leaf G) (by omega)
  rw [e]
  simp only [Source.Adaptive.Readout.Packed.transfer]
  cases slot with
  | none => rfl
  | some j =>
    obtain ⟨hi,hk⟩ := split_rank i.1 i.2
    obtain ⟨hj,hl⟩ := split_rank j.1 j.2
    simp only [Fintype.card_fin,Rank.position_fin] at hi hj hk hl
    simp only [nextNum,Option.map_some,hi,hj,hk,hl,Fin.val_inj]
    split <;> rfl

theorem nextIssued_eq (i : Readout.Slot u c) :
    nextIssued z (Rank.position i) (slot.map Rank.position)
      (feed p s (issued p w u c k + Rank.position i)) =
    plan p D (T (.issued i)) := by
  have e : feed p s (issued p w u c k + Rank.position i) =
      plan p D (.var (.issued i)) := by
    rw [feed,plan,Device.consecutive,issued_rank,issued_succ]
    exact congrArg (Formula.leaf G) (by omega)
  rw [e]
  simp only [Source.Adaptive.Readout.Packed.transfer]
  cases slot with
  | none => rfl
  | some j =>
    rw [Option.map_some,nextIssued,sameAt_eq]
    rfl

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
