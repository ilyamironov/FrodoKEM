import PublicControlSeed
import PublicOpcodeRead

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
open WideRead.Board
open Expr (K)
open Source.Adaptive.Readout.Packed (EndPin)
def controlBase := Address.bankEnd+Expr.answer+1+Expr.field

variable (x : Input) [∀ i, NeZero (x.u i)] (i : ℕ)
    (z : Packet x.p (x.u i) (x.c i)) (idx : Option ℕ)
    (ops : List (Source.Opcode x.p)) (limit : ops.length ≤ x.q i)

local notation "board" => place x.p (x.w i) (x.u i) (x.c i) (x.q i) (K x i)
local notation "bus" => WideRead.Board.controller board z idx ops limit
local notation "L" => WideRead.Board.control z idx ops (x.w i) (x.q i)
local notation "raw" => Shadow.raw x.p (WideRead.span x.p (x.w i) (x.q i) (K x i))
local notation "field" => Shadow.fields x.p (x.u i)
local notation "T" => Tail x.p (x.w i) (x.u i) (x.c i) (x.q i)

theorem control_dst (j : EndPin x.p (x.w i) (x.u i)) :
    ((bus).dst j).val = Address.bankEnd.eval x i + Rank.position j := by
  change raw + (field + Rank.position (recv j : T)) =
    (Address.first.eval x i + field) + Rank.position j
  rw [Address.first_eq,recv, Rank.position_inl]
  exact (Nat.add_assoc _ _ _).symm

theorem control_tmp (j : (control z idx ops (x.w i) (x.q i)).Room) :
    ((bus).tmp j).val = controlBase.eval x i +
      @Rank.position _ (control z idx ops (x.w i) (x.q i)).finite
        (control z idx ops (x.w i) (x.q i)).rank j := by
  let f := WideRead.Board.embed L (Readout.Packed.controller_cost (rows z)
    (Physical.emptyEntry x.p (x.w i)) idx (2*x.q i) ops limit).2
  change raw + (field + Rank.position (ctl (f j) : T)) =
    (Address.first.eval x i + field + Expr.answer.eval x i + 1 +
      Readout.PackedDetector.F x.p) + _
  rw [Address.first_eq,Address.answer_eq]
  simp only [ctl,Rank.position_inr,Rank.position_inl,Rank.position_fin,
    Fintype.card_fin,Fintype.card_unit,Nat.add_assoc]
  rfl
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
