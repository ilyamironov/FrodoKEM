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
namespace Transfer
variable {p : Profile} {w u c k : ℕ}

/-! Cursor updates use the same four one-hot banks as initialization.
A decrement wraps only inside the selected bank. The skip bit has
a special hold behavior, while a latched ciphertext uses a fixed mask. -/

inductive Zone where
  | target | left | right | user | reply | skip | latch
  deriving DecidableEq

instance : Fintype Zone := ⟨{.target,.left,.right,.user,.reply,.skip,.latch}, by intro j; cases j <;> simp⟩

def zone (p : Profile) (w u j : ℕ) : Zone :=
  if j < w+1 then Zone.target else
  if j < 2*(w+1) then .left else
  if j < 3*(w+1) then .right else
  if j < 3*(w+1)+u then .user else
  if j < 3*(w+1)+u+replyWidth p then .reply else
  if j < 3*(w+1)+u+replyWidth p+1 then .skip else .latch

def bank : Compact.Bit p w u → Zone
  | .target _ => .target
  | .left _ => .left
  | .right _ => .right
  | .user _ => .user
  | .reply _ => .reply
  | .skip => .skip
  | .latch _ => .latch

def offset : Compact.Bit p w u → ℕ
  | .target i => i.val
  | .left i => w+1+i.val
  | .right i => 2*(w+1)+i.val
  | .user i => 3*(w+1)+i.val
  | .reply i => 3*(w+1)+u+i.val
  | .skip => 3*(w+1)+u+replyWidth p
  | .latch i => 3*(w+1)+u+replyWidth p+1+(Compact.position p i).val

theorem offset_eq (b : Compact.Bit p w u) :
    (Compact.index p w u b).val = offset b := by
  cases b with
  | target | left => rfl
  | right i => change w+1+(w+1+i.val) = _; rw [offset]; omega
  | user i => change w+1+(w+1+(w+1+i.val)) = _; rw [offset]; omega
  | reply i => change w+1+(w+1+(w+1+(u+i.val))) = _; rw [offset]; omega
  | skip => change w+1+(w+1+(w+1+(u+(replyWidth p+0)))) = _; rw [offset]; omega
  | latch i =>
    change w+1+(w+1+(w+1+(u+(replyWidth p+(1+(Compact.position p i).val))))) = _
    rw [offset]; omega

theorem zone_eq (b : Compact.Bit p w u) : zone p w u (offset b) = bank b := by
  cases b <;> simp only [offset,bank,zone]
  all_goals repeat first | erw [ite_eq_left (by omega)] | erw [ite_eq_right (by omega)]

def prev (base width j : ℕ) := if j = base then base+width-1 else j-1

theorem prev_eq {n : ℕ} [NeZero n] (base : ℕ) (i : Fin n) :
    prev base n (base+i.val) = base + (i-1).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Fin.coe_sub_one]
    unfold prev
    simp only [Fin.ext_iff,Fin.val_zero]
    split_ifs <;> omega

def mask (p : Profile) (v : Formula.Plan (Token p)) (flip : Bool := false) :=
  let g := formulaGates p
  Formula.lut g (fun x _ _ => x ^^ flip) v (Formula.bit g false) (Formula.bit g false)

def get (p : Profile) (s j : ℕ) :=
  Formula.leaf (formulaGates p) (s+(1+j))

scoped instance replyNonempty (p : Profile) : Nonempty (Fin (replyWidth p)) := ⟨⟨0, by unfold replyWidth;omega⟩⟩
def response (p : Profile) (w u s j : ℕ) (a : Option (Reply p)) :=
  match a with
  | some y => Formula.bit (formulaGates p) (y.2 (valueAt (Fin (replyWidth p)) j))
  | none =>
    Formula.leaf (formulaGates p)
      (s + (1 + (Compact.wires p w u + (4+((1+addressWidth p)+j) + Fintype.card (TagPin p)))))

def untouched (p : Profile) (s j : ℕ) : Zone → Formula.Plan (Token p)
  | .skip => mask p (Formula.bit (formulaGates p) false)
  | _ => mask p (get p s j)

def revised (p : Profile) (w u s j : ℕ) (a : Option (Reply p)) (op : Opcode p) (z : Zone) :=
  let zero := Formula.bit (formulaGates p) false
  let reset := mask p zero (cursorBit w j)
  let read := get p s j
  let rotate := fun base size => mask p (get p s (prev base size j))
  match op,z with
  | .home,.target | .home,.left | .home,.right | .home,.user => reset
  | .target,.target => rotate 0 (w+1)
  | .left,.left => rotate (w+1) (w+1)
  | .right,.right => rotate (2*(w+1)) (w+1)
  | .user,.user => rotate (3*(w+1)) u
  | .challenge,.reply | .submit,.reply | .decap _,.reply =>
    mask p (response p w u s (j-(3*(w+1)+u)) a)
  | .observe,.skip => mask p (Formula.bit (formulaGates p) (a.elim false Prod.fst)) true
  | .clear,.latch => mask p zero
  | .flipBit pos,.latch => mask p read (decide (j = 3*(w+1)+u+replyWidth p+1+(Compact.position p pos).val))
  | _,_ => mask p read

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
