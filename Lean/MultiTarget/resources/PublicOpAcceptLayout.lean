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

/-! Numeric positions for the ciphertext, selected address and reply
bits of an accepted submission. The literal selector is an option so
all profile sizes, including an empty latch, use the same reader. -/
variable {p : Profile} {u w k c b : ℕ}

def literal (a : Cipher p) (j : ℕ) :=
  (valueAt (Option (Position p)) (j+1)).elim false (Source.fill a)

theorem literal_eq (a : Cipher p) (j : Position p) :
    literal a (Rank.position j) = Source.fill a j := by
  rw [literal,← Rank.position_some,valueAt_pos]
  rfl

theorem compact_pos (j : Position p) : (Compact.position p j).val = Rank.position j := by
  rcases j with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩ <;>
    simp only [Rank.position_inl,Rank.position_inr,Rank.position_pair,Rank.position_fin,
      Fintype.card_prod,Fintype.card_fin] <;> rfl

def userOffset (w j : ℕ) := 1+((w+1)+((w+1)+((w+1)+j)))
def rawLatch (p : Profile) (w u src j : ℕ) (a : Option (Cipher p)) :=
  match a with
  | some ct => Formula.bit (formulaGates p) (literal ct j)
  | none => Formula.leaf (formulaGates p) (src + userOffset w (u+(replyWidth p+(1+j))))

def tagOffset (p : Profile) (w u i j : ℕ) :=
  1+(Compact.wires p w u + (j + Fintype.card (TagPin p)*i))

theorem rawLatch_eq (w u c k src : ℕ) (a : Option (Cipher p)) (j : Position p) :
    rawLatch p w u src (Rank.position j) a =
      plan p (Device.consecutive src) (payload (w:=w) (u:=u) (c:=c) (k:=k+1) a j) := by
  cases a with
  | none => rw [← compact_pos]; rfl
  | some ct => rw [rawLatch,literal_eq]; rfl

def selection (p : Profile) (w u src j : ℕ) (pre : Bool) :=
  if pre then Formula.bit (formulaGates p) false
  else Formula.leaf (formulaGates p) (src+tagOffset p w u 0 (4+j))

def answer (p : Profile) (w u src j : ℕ) :=
  Formula.leaf (formulaGates p)
    (src + tagOffset p w u 1 (4+((1+addressWidth p)+(j+1))))

theorem sel_eq (w u c k src : ℕ) (j : AddrPin p) :
    selection p w u src j.val false =
      plan p (Device.consecutive src)
        (NormalForm.BitCircuit.Expr.var (WireBit.tag (w:=w) (u:=u) (c:=c) (k:=k+1)
          (p:=p) 0 (.inr (.inl j)))) := by
  unfold selection tagOffset
  simp only [Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero]
  change _ = Formula.leaf _ (src + (1+(Fintype.card (Fin (Compact.wires p w u)) +
    (Fintype.card (Fin 4) + j.val + Fintype.card (TagPin p)*(0 : Fin (2*(k+1)+2)).val))))
  simp

theorem answer_eq (w u c k src : ℕ) (j : Fin (8*p.secBytes)) :
    answer p w u src j.val =
      plan p (Device.consecutive src)
        (NormalForm.BitCircuit.Expr.var (WireBit.tag (w:=w) (u:=u) (c:=c) (k:=k+1)
          (p:=p) 1 (.inr (.inr (Packed.Tick.pin j))))) := by
  change _ = Formula.leaf _ (src + (1+(Fintype.card (Fin (Compact.wires p w u)) +
    (Fintype.card (Fin 4)+(Fintype.card (AddrPin p)+(j.val+1)) +
      Fintype.card (TagPin p)*(1 : Fin (2*(k+1)+2)).val))))
  rw [show (1 : Fin (2*(k+1)+2)).val = 1 by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]]
  simp only [answer,tagOffset,AddrPin,Fintype.card_fin]

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
