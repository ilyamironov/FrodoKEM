import PublicGenStart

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

/-! The detector reads the record suffix after the live header,
source work area, dirty bit, reply buffer and sparse table. Its offset
is independent of the current replay stack, including the first row. -/
open Source.Adaptive.Readout.Packed (HistoryPin prime)
open Joint.Switch.Focus (singleBatch)
variable {p : Profile} {u c : ℕ}

def detectorBase (p : Profile) (w q : ℕ) :=
  portWidth p + Source.Translate.width p w + 1 + 8*p.secBytes +
    Physical.tableWidth p (addressWidth p) (2*(q+q))

def detectorSrc (p : Profile) (w q _k _src : ℕ) (j : HistoryPin p w (2*q)) : ℕ :=
  detectorBase p w q + j.val

def detectorExpr := Expr.port + (Expr.seed + (Expr.w+1)) + 1 + Expr.out +
  Expr.slots*(1+(Expr.addr+(1+Expr.seed)))

theorem detectorExpr_eq (x : Input) (i : ℕ) :
    detectorExpr.eval x i = detectorBase x.p (x.w i) (x.q i) := rfl

variable [NeZero u]

def detectorStart (w q k : ℕ) (z : Packet p u c) (idx : Option ℕ) (len : ℕ) :=
  singleBatch p (prime (rows z) (Physical.emptyEntry p w) idx (2*q) len)
    (detectorSrc p w q k) Device.consecutive

theorem detectorSrc_eq (w q k : ℕ) (z : Packet p u c) (idx : Option ℕ)
    (ops : List (Opcode p)) (limit : ops.length ≤ q) (s : ℕ) (j : HistoryPin p w (2*q)) :
    ((WideRead.Board.controller (WideRead.Board.place p w u c q k) z idx ops limit).src j).val =
      detectorSrc p w q k s j := by
  change portWidth p + (Source.Translate.width p w +
      (1 + (8*p.secBytes + (Physical.tableWidth p (addressWidth p) (2*(q+q)) + j.val)))) = _
  simp only [detectorSrc,detectorBase,Nat.add_assoc]

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
