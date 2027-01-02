import PublicGenExtract
import ReaderObsDivision
import ReaderCompare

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
/-! Decode the compact register in physical wire order. The initial
history is read directly from the padded records. The probe counter
uses a separate one-hot zero for each user. -/
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime)
open Source.Adaptive.Readout.Packed.Tick (Cell seed running cardTime cardPayload)
open Control.Structural (Pass)
open Formula (Item)
variable {p : Profile} {w u c k q : ℕ} [NeZero u]

def tagsWidth (p : Profile) (k : ℕ) :=
  (2*k+2) * (4 + ((1+addressWidth p) + Source.replyWidth p))

theorem tagsWidth_eq (p : Profile) (k : ℕ) :
    Fintype.card (Fin (2*k+2) × TagPin p) = tagsWidth p k := by
  simp only [tagsWidth,TagPin,Source.Adaptive.Readout.Packed.AddrPin,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]

def initPlan (p : Profile) (w u c k j : ℕ)
    (cursor : Bool) (tag : Formula.Plan (Token p)) :=
  let base := 1+Compact.wires p w u
  let bottom := base+tagsWidth p k
  let stop := bottom+(k+1)
  let bit := Formula.bit (formulaGates p)
  if j < 1 then bit true else
  if j < base then bit cursor else
  if j < bottom then tag else
  if j < stop then bit false else
  if j < stop+1 then bit true else
  if j < stop+1+u*c then bit (decide ((j-(stop+1))%c = 0)) else bit false

private theorem loc (b : WireBit p w u c k) :
    Rank.position b = Rank.position (Source.Adaptive.Readout.Packed.bankMap p w u c k b) := rfl

theorem initPlan_eq (z : Packet p u c) (b : WireBit p w u c k) (j : ℕ)
    (hj : j = Rank.position b)
    (cursor : Bool) (tag : Formula.Plan (Token p))
    (h₁ : ∀ a, j-1 = (Compact.index p w u a).val →
      cursor = Compact.bits (Source.start p w u) a)
    (h₂ : ∀ (i : Fin (2*k+2)) (a : TagPin p),
      j-(1+Compact.wires p w u) = Rank.position (i,a) →
      tag = plan p (history p w q 0) (prime (Source.Adaptive.Readout.Packed.rows z)
        (Physical.emptyEntry p w) none (2*q) k (.tag i a))) :
    initPlan p w u c k j cursor tag =
      plan p (history p w q 0) (prime (Source.Adaptive.Readout.Packed.rows z)
        (Physical.emptyEntry p w) none (2*q) k b) := by
  unfold initPlan
  dsimp only
  rw [loc] at hj
  cases b <;> simp only [Source.Adaptive.Readout.Packed.bankMap,Equiv.coe_fn_mk,Rank.position_fin,Rank.position_inl,Rank.position_inr,
    Rank.position_unit,Fintype.card_unit,Fintype.card_fin,tagsWidth_eq] at hj
  · rw [ite_eq_left (by omega)]
    rfl
  · rename_i a
    have h := (Compact.index p w u a).isLt
    rw [ite_eq_right (by omega),ite_eq_left (by omega),h₁ a (by omega)]
    rfl
  · rename_i i b
    have h := Rank.position_lt (i,b)
    rw [tagsWidth_eq] at h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact h₂ i b (by omega)
  · rename_i i
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  · rename_i i
    have h := Rank.position_lt i
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
    have hd := (split_rank i.1 i.2).2
    rw [Fintype.card_fin,Rank.position_fin] at hd
    rw [show j-(1+Compact.wires p w u+tagsWidth p k+(k+1)+1) = Rank.position i by omega,
      hd,show decide (i.2.val=0) = decide (0=i.2.val) by simp [eq_comm]]
    rfl
  · simp only [Fintype.card_prod,Fintype.card_fin] at hj
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  · simp only [Fintype.card_prod,Fintype.card_fin] at hj
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
