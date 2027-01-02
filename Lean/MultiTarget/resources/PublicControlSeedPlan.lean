import PublicControlSeedLayout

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
namespace DetectorSeed
open Source.Adaptive.Readout.Packed (prime)

variable {p : Profile} {w u c q k : ℕ} [NeZero u]

/-- Only the history wires, the comparison bank and the terminal flag
can differ from the initial layer used by the selector. -/
def replace (p : Profile) (w u k j : ℕ) (probe : Option ℕ)
    (init tag : Formula.Plan (Token p)) :=
  let base := 1+Compact.wires p w u
  let bottom := base+tagsWidth p k
  let stop := bottom+(k+1)
  let bit := Formula.bit (formulaGates p)
  if j < base then init else
  if j < bottom then tag else
  if j < stop then bit (threshold probe (j-bottom)) else
  if j < stop+1 then bit (decide (probe = none)) else init

private theorem loc (b : WireBit p w u c k) :
    Rank.position b = Rank.position (bankMap p w u c k b) := rfl

theorem replace_eq (z : Packet p u c) (b : WireBit p w u c k) (j : ℕ)
    (hj : j = Rank.position b) (probe : Option ℕ) (m : ℕ)
    (init tag : Formula.Plan (Token p))
    (h₁ : init = plan p (history p w q 0) (prime (rows z)
      (Physical.emptyEntry p w) none (2*q) k b))
    (h₂ : ∀ (i : Fin (2*k+2)) (a : TagPin p),
      j-(1+Compact.wires p w u) = Rank.position (i,a) →
      tag = plan p (detectorSrc p w q m 0) (prime (rows z)
        (Physical.emptyEntry p w) probe (2*q) k (.tag i a))) :
    replace p w u k j probe init tag =
      plan p (detectorSrc p w q m 0) (prime (rows z)
        (Physical.emptyEntry p w) probe (2*q) k b) := by
  unfold replace
  dsimp only
  rw [loc] at hj
  cases b <;> simp only [bankMap,Equiv.coe_fn_mk,Rank.position_fin,Rank.position_inl,Rank.position_inr,
    Rank.position_unit,Fintype.card_unit,Fintype.card_fin,tagsWidth_eq] at hj
  · rw [ite_eq_left (by omega)]
    exact h₁
  · rename_i a
    have h := (Compact.index p w u a).isLt
    rw [ite_eq_left (by omega)]
    exact h₁
  · rename_i i b
    have h := Rank.position_lt (i,b)
    rw [tagsWidth_eq] at h
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact h₂ i b (by omega)
  · rename_i i
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show j-(1+Compact.wires p w u+tagsWidth p k) = i.val by omega]
    rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  all_goals
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h₁
end DetectorSeed
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
