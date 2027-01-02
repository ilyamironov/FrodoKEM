import PublicOpAcceptLayout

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
set_option maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Selector
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing plan formulaGates)
open Source.Adaptive
open Source.Adaptive.Readout
open Source (Position Cipher latchWidth replyWidth)
open Source.Adaptive.Readout.Packed (WireBit TagPin AddrPin Gate Mux payload)
open Source.Adaptive.Readout.Packed.Tick (rawField rawReply liftOut Channel)
open Source.Adaptive.Readout.Pulse.Payload (Pin)
open Source.Adaptive.Readout.Hardware (Device)
open Control.Structural (Pass)
open Formula (Item)
namespace Accept

variable {p : Profile} {b : ℕ}
def pinStart (p : Profile) (w b : ℕ) := 20+(b+1)+3*(w+1)+2*Source.frameWidth p

def rawPlan (p : Profile) (w u b src j : ℕ) (a : Option (Cipher p)) (pre reply : Bool) (l : ℕ) :=
  let users := pinStart p w b
  let cipher := users+u
  let choice := cipher+latchWidth p
  let result := choice+(1+addressWidth p)
  let bit := Formula.bit (formulaGates p)
  if j < 20 then bit (decide (j = if reply then 19 else if pre then 15 else 17)) else
  if j < 20+(b+1) then bit (decide (j-20 = if reply then 0 else if pre then l else 0)) else
  if j < users then bit false else
  if j < cipher then
    if reply then bit false else Formula.leaf (formulaGates p) (src+userOffset w (j-users))
  else if j < choice then
    if reply then bit false else rawLatch p w u src (j-cipher) a
  else if j < result then
    if reply then bit false else selection p w u src (j-choice) pre
  else if reply then answer p w u src (j-result) else bit false

def raw (p : Profile) (w u c b k : ℕ) (a : Option (Cipher p)) (pre reply : Bool) (l : ℕ) :
    Pin p w u b → Gate p w u c (k+1) :=
  if reply then rawReply else rawField a pre l

theorem users_eq (p : Profile) (w u c k src : ℕ) (j : Fin u) :
    Formula.leaf (formulaGates p) (src+userOffset w j.val) =
      plan p (Device.consecutive src)
        (NormalForm.BitCircuit.Expr.var (WireBit.reg (p:=p) (w:=w) (u:=u)
          (c:=c) (k:=k+1) (.user j))) := rfl

theorem latch_card (p : Profile) : Fintype.card (Source.Position p) = latchWidth p := by
  simp only [Source.Position,latchWidth,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem rawPlan_eq (w u c k src : ℕ) (j : Pin p w u b) (a : Option (Cipher p))
    (pre reply : Bool) (l : ℕ) :
    rawPlan p w u b src (Rank.position j) a pre reply l =
      plan p (Device.consecutive src) (raw p w u c b k a pre reply l j) := by
  unfold rawPlan pinStart
  dsimp only
  rcases j with j|j|⟨i,j⟩|⟨i,j⟩|j|j|j|j <;> simp only [Rank.position_inr,Rank.position_inl,
    Rank.position_fin,Fintype.card_prod,Fintype.card_fin,latch_card]
  · erw [ite_eq_left j.isLt]
    cases reply <;> cases pre <;> simp [raw,rawReply,rawField,plan,Fin.ext_iff]
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    cases reply <;> rfl
  · have h := Rank.position_lt (i,j)
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    cases reply <;> rfl
  · have h := Rank.position_lt (i,j)
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    cases reply <;> rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [← Nat.add_assoc,Nat.add_sub_cancel_left]
    cases reply
    · exact users_eq p w u c k src j
    · rfl
  · have h := Rank.position_lt j
    rw [latch_card] at h
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [← Nat.add_assoc,Nat.add_sub_cancel_left]
    cases reply
    · exact rawLatch_eq w u c k src a j
    · rfl
  · have h : j.val < 1+addressWidth p := j.isLt
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [← Nat.add_assoc,Nat.add_sub_cancel_left]
    cases reply
    · cases pre
      · exact sel_eq w u c k src j
      · rfl
    · rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    simp only [← Nat.add_assoc,Nat.add_sub_cancel_left]
    cases reply
    · rfl
    · exact answer_eq w u c k src j

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
