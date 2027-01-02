import PublicOpAcceptLift
import PublicOpRegularTime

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
open Packed.Tick (signal coded found)
open Formula (Scanned)
open Control.Structural (advance)
variable {p : Profile} {w u c k b : ℕ}

def tag (p : Profile) (w u src i j : ℕ) :=
  Formula.leaf (formulaGates p) (src+tagOffset p w u i j)

def join (p : Profile) (a b : Formula.Plan (Token p)) :=
  Formula.lut (formulaGates p) (fun x y _ => x || y) a b (Formula.bit (formulaGates p) false)

def conj (p : Profile) (a b : Formula.Plan (Token p)) :=
  Formula.lut (formulaGates p) (fun x y _ => x && y) a b (Formula.bit (formulaGates p) false)

def mux (p : Profile) (a b c : Formula.Plan (Token p)) :=
  Formula.lut (formulaGates p) (fun x y z => if x then y else z) a b c

def test (p : Profile) (w u src i : ℕ) :=
  let bit := tag p w u src i
  join p (join p (bit 0) (bit 1)) (join p (bit 2) (bit 3))

theorem tag_eq (p : Profile) (w u c k src : ℕ) (i : Fin (2*(k+1)+2)) (j : Fin 4) :
    tag p w u src i.val j.val =
      plan p (Device.consecutive src)
        (NormalForm.BitCircuit.Expr.var (WireBit.tag (w:=w) (u:=u) (c:=c) (k:=k+1)
          (p:=p) i (.inl j))) := by
  change _ = Formula.leaf _ (src + (1+(Fintype.card (Fin (Compact.wires p w u)) +
    (j.val+Fintype.card (TagPin p)*i.val))))
  rw [Fintype.card_fin]
  rfl

theorem test_eq (p : Profile) (w u c k src : ℕ) (i : Fin (2*(k+1)+2)) :
    test p w u src i.val = plan p (Device.consecutive src)
      (found (p:=p) (w:=w) (u:=u) (c:=c) (k:=k) i) := by
  unfold test
  dsimp only
  erw [tag_eq p w u c k src i 0,tag_eq p w u c k src i 1,
    tag_eq p w u c k src i 2,tag_eq p w u c k src i 3]
  rfl

theorem one (k : ℕ) : (1 : Fin (2*(k+1)+2)).val = 1 := by
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]

theorem first_eq (p : Profile) (w u c k src : ℕ) :
    tag p w u src 0 2 = plan p (Device.consecutive src)
      (Packed.tag (p:=p) (w:=w) (u:=u) (c:=c) (k:=k) 2) :=
  tag_eq p w u c k src 0 2

theorem second_eq (p : Profile) (w u c k src : ℕ) :
    tag p w u src 1 3 = plan p (Device.consecutive src)
      (Packed.Tick.second (p:=p) (w:=w) (u:=u) (c:=c) (k:=k)) :=
  (congrArg (fun i => tag p w u src i 3) (one k).symm).trans (tag_eq p w u c k src 1 3)

theorem test_zero (p : Profile) (w u c k src : ℕ) :
    test p w u src 0 = plan p (Device.consecutive src)
      (found (p:=p) (w:=w) (u:=u) (c:=c) (k:=k) 0) :=
  test_eq p w u c k src 0

theorem test_one (p : Profile) (w u c k src : ℕ) :
    test p w u src 1 = plan p (Device.consecutive src)
      (found (p:=p) (w:=w) (u:=u) (c:=c) (k:=k) 1) :=
  (congrArg (test p w u src) (one k).symm).trans (test_eq p w u c k src 1)

theorem phases (j : Pulse.Phase b) :
    (Rank.position j = b+2 ↔ Pulse.phase j = .boot) ∧
    (Rank.position j = 1 ↔ Pulse.phase j = .pre 0) ∧
    (Rank.position j = b+3 ↔ Pulse.phase j = .post 0) ∧
    (Rank.position j = b+3 ↔ Control.Structural.advance (Pulse.phase j) = .boot) := by
  rcases j with ⟨_|_,_|⟨_|v,hv⟩⟩ <;>
    simp [Pulse.phase,Control.Structural.advance,Fintype.card_option,Fintype.card_fin] <;> omega

theorem off_eq (l : ℕ) (j : Channel p w u b) : Packed.Tick.signal l (.inl none) j = false := by
  cases j <;> simp [Packed.Tick.signal,Pulse.emit,coded]

theorem pre_eq (l : ℕ) (j : Channel p w u b) :
    mark b (Rank.position j) 16 0 = Packed.Tick.signal l (.inl (some .requestPre)) j :=
  mark_eq .requestPre 16 rfl 0 j

theorem save_eq (a : Pulse.Phase b) (l : ℕ) (j : Channel p w u b) :
    (if Rank.position a = b+3 then mark b (Rank.position j) 18 (l+1) else false) =
      Packed.Tick.signal l (Pulse.ordinary (Control.Structural.advance (Pulse.phase a)) .saveReply) j := by
  simp only [(phases a).2.2.2, Pulse.ordinary]
  split
  · exact mark_eq .saveReply 18 rfl (l+1) j
  · exact (off_eq l j).symm

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
