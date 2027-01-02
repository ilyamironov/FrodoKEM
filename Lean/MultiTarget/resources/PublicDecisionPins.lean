import PublicGen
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
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


namespace Decision
open UniformCircuit.Routine.Streaming
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.PackedDetector (A F)
open Source.Adaptive.Readout.Hardware (route Room0 single)
open Joint.Switch.Focus (missing plan formulaGates fields fields_emit plan_size reverseTag)
open Address (layout pos number)
open Expr (K)
open Formula (Scanned Item)

/-! Wire offsets for the post-query decision. Its query workspace is
packed immediately after the address layer's actual scratch extent. -/
open WideRead.Board
open WideRead (lanePin dirtyPin workPin replyPin)

def laneBase := Address.bankEnd+Expr.answer
def replyBase := laneBase + 1
def workBase := Expr.port+Expr.seed
def dirtyBase := Expr.port+(Expr.seed+(Expr.w+1))
def chooseBase := Address.bankEnd+2

variable (x : Input) [∀ i, NeZero (x.u i)] (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
local notation "tailPos" => fun j => Rank.position (j : Tail x.p (x.w i) (x.u i) (x.c i) (x.q i))
local notation "raw" => Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i))
local notation "f" => Shadow.fields x.p (x.u i)

theorem op_eq (j : Fin 2) :
    pos x i z (.inl (.inl j)) = Address.bankEnd.eval x i + j.val := by
  change raw + (f + (tailPos) (recv (.inl j))) = Address.first.eval x i + f + j.val
  rw [Address.first_eq]
  simp only [recv,Rank.position_inl,Rank.position_fin,Nat.add_assoc]

theorem choose_eq (j : Fin (x.w i+1)) :
    pos x i z (.inl (.inr (.inl j))) = chooseBase.eval x i + j.val := by
  change raw + (f + (tailPos) (recv (.inr (.inl j)))) =
    Address.first.eval x i + f + 2 + j.val
  rw [Address.first_eq]
  simp only [recv,Rank.position_inl,Rank.position_inr,Rank.position_fin,Fintype.card_fin,Nat.add_assoc]

theorem lane_eq : pos x i z lanePin = laneBase.eval x i := by
  change raw + (f + (tailPos) lane) =
    Address.first.eval x i + f + Expr.answer.eval x i
  rw [Address.first_eq,Address.answer_eq]
  simp only [lane,Rank.position_inl,Rank.position_inr,Rank.position_unit,Nat.add_assoc,Nat.add_zero]

theorem reply_eq (j : Fin (F x.p)) :
    pos x i z (replyPin j) = replyBase.eval x i + j.val := by
  change raw + (f + (tailPos) (WideRead.Board.reply j)) =
    Address.first.eval x i + f + Expr.answer.eval x i + 1 + j.val
  rw [Address.first_eq,Address.answer_eq]
  simp only [WideRead.Board.reply,Rank.position_inl,Rank.position_inr,Rank.position_fin,Fintype.card_unit,Nat.add_assoc]

theorem dirty_eq : pos x i z dirtyPin = dirtyBase.eval x i := by
  change portWidth x.p + (8*x.p.seedSEBytes+(x.w i+1)+0) = _
  rw [Nat.add_zero]
  rfl

theorem work_eq (j : Fin (x.w i+1)) :
    pos x i z (workPin j) = workBase.eval x i + j.val := by
  change portWidth x.p + (8*x.p.seedSEBytes + j.val) = _
  rw [← Nat.add_assoc]
  rfl

theorem out_eq :
    ((WideRead.second (layout x i z)).dst ()).val = Loader.width x i := rfl

end Decision
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
