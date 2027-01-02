import PublicOpTransferCode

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
variable (s : ℕ) (a : Option (Reply p))
open Source.Adaptive.Readout.Packed (drive)
local notation "src" => Device.consecutive (J:=WireBit p w u c (k+1)) s

theorem socket_live (b : Compact.Bit p w u) (flip : Bool) :
    plan p src (socket a (.live b,flip)) = mask p (get p s (offset b)) flip := by
  rw [← offset_eq]
  rfl

theorem socket_answer (j : Fin (replyWidth p)) :
    plan p src (socket a (.answer j,false)) = mask p (response p w u s j.val a) := by
  cases a with
  | none =>
    rw [response,socket,plan]
    unfold mask
    congr 1
    have rank : ∀ b : WireBit p w u c (k+1), Rank.position b =
        Rank.position (bankMap p w u c (k+1) b) := fun _ => rfl
    simp only [drive,plan,Device.consecutive,rank,bankMap,Equiv.coe_fn_mk,Rank.position_inl,
      Rank.position_inr,Rank.position_pair,Rank.position_fin,Fintype.card_fin,Fintype.card_unit,
      show (1 : Fin (2*(k+1)+2)).val = 1 by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)],
      Nat.mul_one,Source.Adaptive.Readout.Packed.AddrPin]
  | some y =>
    have h : valueAt (Fin (replyWidth p)) j.val = j := valueAt_pos j
    rw [response,h]
    rfl

theorem untouched_eq (b : Compact.Bit p w u) :
    untouched p s (offset b) (bank b) = plan p src (socket a (Compact.hold b)) := by
  cases b <;> first | exact (socket_live _ _ _ _).symm | rfl

variable [NeZero u]
theorem revised_eq (op : Opcode p) (b : Compact.Bit p w u) :
    revised p w u s (offset b) a op (bank b) = plan p src (socket a (Compact.source op b)) := by
  have bit : cursorBit w (offset b) = Compact.bits (Source.start p w u) b :=
    offset_eq b ▸ cursorBit_index b
  cases op <;> cases b <;> simp only [Compact.source,bank,revised]
  all_goals try exact (socket_live _ _ _ _).symm
  all_goals try rfl
  all_goals try rw [bit];rfl
  all_goals try rw [socket_answer,offset,Nat.add_sub_cancel_left]
  all_goals try rw [socket_live,offset,prev_eq,offset]
  · rename_i i
    have h := prev_eq 0 i
    rw [Nat.zero_add,Nat.zero_add] at h
    rw [socket_live,offset,h,offset]
  · rename_i a i
    simp only [socket_live,offset,add_right_inj,Fin.val_inj,Equiv.apply_eq_iff_eq]

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
