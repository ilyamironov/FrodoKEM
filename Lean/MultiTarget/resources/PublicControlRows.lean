import PublicOpState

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
open Readout.Packed (row completeRow EndPin end_size)
open Joint.Switch.Focus.Guard (normal choose_val scanBoth)

def detectorFinish (p : Profile) (w u c : ℕ) :=
  normal p (completeRow (p:=p) (w:=w) (u:=u) (c:=c))

def detectorAdvance [NeZero u] (w : ℕ) (z : Packet p u c) (k : ℕ) (op : Source.Opcode p) :=
  normal p (row (w:=w) (k:=k) (rows z) op)

def detectorAdvanceReader (n : Counter In d l) (op : Source.Opcode x.p) :
    Formula.Batch.Reader G In d Z (fun i z r => detectorAdvance (x.w i) z (l i z r) op) := by
  refine Formula.Batch.ranged ((regCounter x n).congr ?_) ?_
    (fun src => Step.stateItem x src (n.weakenBy 2) (Step.cur x d) op) ?_
  · intro i z r _
    exact (register_size ..).symm
  · intro i z r t j
    exact congrArg (t+·) (Rank.position_enum (A:=WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) j)
  · intro s src i z r hr j hj
    let J := WireBit x.p (x.w i) (x.u i) (x.c i) (l i z (r.drop 2))
    exact Step.state_eq x src (n.weakenBy 2) (Step.cur x d) op i z r hr (Rank.enum J j)
      (hj.trans (Rank.position_enum j).symm)

namespace DetectorRow
open Step (wireAt wire_eq beforeBase answerBase onReg mux mux_eq)

def finishItem (src : Counter In d s) (idx : Counter In d v) : Item In d Z :=
  let keep := wireAt x src ((answerBase x (Counter.const 0)).add idx)
  let last := wireAt x src ((beforeBase x (Counter.const 0)).add (Counter.const 1))
  let target := wireAt x src ((Counter.const 1).add (idx.sub (Counter.const 2)))
  Item.choose (Read.lt idx (Counter.const 2)) keep
    (Item.choose (Read.lt idx (Address.number x d (2+(Expr.w+1))))
      (mux x (onReg x src) (Item.both G last target) keep) keep)

theorem finish_eq (src : Counter In d s) (idx : Counter In d v) (i : ℕ)
    (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (j : EndPin x.p (x.w i) (x.u i))
    (hj : v i z r = Rank.position j) :
    (finishItem x src idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (completeRow (c:=x.c i) j) := by
  have keep := wire_eq x src ((answerBase x (Counter.const 0)).add idx) (i:=i) (z:=z) (r:=r)
    (WireBit.answer (c:=x.c i) (k:=0) j) (by rw [Step.answer_eq,hj];rfl)
  rw [finishItem,choose_val,choose_val]
  simp only [decide_eq_true_eq,show Expr.eval x (2+(Expr.w+1)) i = 2+(x.w i+1) by rfl]
  rcases j with j|j|j <;>
    simp only [Rank.position_inl,Rank.position_inr,Rank.position_fin,Fintype.card_fin] at hj
  · rw [ite_eq_left (by omega)]
    exact keep
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),completeRow]
    refine mux_eq x ?_ (scanBoth ?_ ?_) keep
    · exact wire_eq x src (Counter.const 0) _ rfl
    · apply wire_eq
      rw [Transfer.last_rank]
      rfl
    · apply wire_eq
      change 1 + (v i z r - 2) = 1 + j.val
      omega
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact keep

end DetectorRow

def detectorFinishReader (d : ℕ) :
    Formula.Batch.Reader G In d Z (fun i _ _ => detectorFinish x.p (x.w i) (x.u i) (x.c i)) := by
  refine Formula.Batch.ranged ((Address.number x d Expr.answer).congr ?_) ?_
    (fun src => DetectorRow.finishItem x src (Step.cur x d)) ?_
  · intro i z r _
    exact (end_size ..).symm
  · intro i z r t j
    exact congrArg (t+·) (Rank.position_enum (A:=EndPin x.p (x.w i) (x.u i)) j)
  · intro s src i z r _ j hj
    exact DetectorRow.finish_eq x src (Step.cur x d) i z r (Rank.enum (EndPin x.p (x.w i) (x.u i)) j)
      (hj.trans (Rank.position_enum j).symm)

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
