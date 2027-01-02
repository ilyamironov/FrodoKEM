import PublicOpRegularPattern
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
open Joint.Switch.Focus (missing plan formulaGates plan_anyOf)
open Source.Adaptive
open Source.Adaptive.Readout
open Source.Adaptive.Readout.Packed.Tick (Channel signal running Triple)
open Source.Adaptive.Readout.Hardware (Device)
open Control.Structural (Pass advance)
open Formula (Item)
namespace Reg
variable {p : Profile} {w u c b k : ℕ}

open Source (frameCode Opcode)
open Packed.Tick (localAt coded)
open Pulse (phase)
local notation "pos" => Rank.position

/-! Group opcodes according to their effect on the replay clock. -/
inductive Kind (p : Profile)
  | idle | emit (m : Pattern p) | lane

def kind : Opcode p → Kind p
  | .x | .load _ => .emit {op := 1, dst := true}
  | .cx => .emit {op := 2, dst := true, lhs := true}
  | .ccx => .emit {op := 3, dst := true, lhs := true, rhs := true}
  | .had => .emit {op := 4, dst := true}
  | .t => .emit {op := 5, dst := true}
  | .tdg => .emit {op := 6, dst := true}
  | .read v => .emit {op := 7, dst := true, a := frameCode p v}
  | .swap v z => .emit {op := 8, dst := true, a := frameCode p v, b := frameCode p z}
  | .expand => .emit {op := 9}
  | .transform => .lane
  | _ => .idle

inductive Fits (y : Packed.Tick.Triple w) : Kind p → Command p w u → Prop
  | idle : Fits y .idle .idle
  | localGate (m : Pattern p) (g : Local (Source.Frame p) (w+1))
      (ok : Pulse.Payload.describe (u:=u) (.gate g) = m.fields y) : Fits y (.emit m) (.gate g)
  | expand : Fits y (.emit {op := 9}) .expand
  | lane : Fits y .lane .transform

theorem fits (op : Opcode p) (y : Packed.Tick.Triple w) :
    Fits (u:=u) y (kind op) (localAt op y) := by
  cases op <;> first | exact .idle | exact .expand | exact .lane | exact .localGate _ _ rfl

theorem nilSignal (j : Channel p w u b) (l : ℕ) : Packed.Tick.signal l (.inl none) j = false := by
  rcases j with _|j
  · rfl
  · simp [Packed.Tick.signal,Pulse.emit,Packed.Tick.coded]

theorem boot_pos (a : Pulse.Phase b) :
    pos a = b+2 ↔ phase a = .boot := by
  rcases a with ⟨_|_,_|v⟩ <;>
    simp [Pulse.phase,Fintype.card_option,Fintype.card_fin]; omega

def Pattern.ordinary (m : Pattern p) (w b y dep j h : ℕ) :=
  if phaseAt b h = b+2 then m.mask w b y dep j else false

theorem Pattern.ordinary_eq (m : Pattern p) (y : Packed.Tick.Triple w) (op : Pulse.Code p w u)
    (he : Pulse.Payload.describe op = m.fields y) (j : Channel p w u b) (t : Pulse.Time b) :
    m.ordinary w b (pos y) (op.position t.2.2.val) (pos j) (pos t) =
      Packed.Tick.signal t.2.2.val (Pulse.ordinary (phase t.1) op) j := by
  simp only [ordinary,phaseAt_eq,boot_pos,Pulse.ordinary]
  split_ifs
  · exact m.mask_eq y op he _ j
  · exact (nilSignal j _).symm

def probeBit (p : Profile) (w b y j h : ℕ) :=
  if phaseAt b h = 1 then ({op := 12} : Pattern p).mask w b y 0 j
  else if phaseAt b h = b+3 then ({op := 13} : Pattern p).mask w b y 0 j
  else false

theorem probeBit_eq (y : Packed.Tick.Triple w) (j : Channel p w u b) (t : Pulse.Time b) :
    probeBit p w b (pos y) (pos j) (pos t) =
      Packed.Tick.signal t.2.2.val (Pulse.probe (phase t.1) .lanePre .lanePost) j := by
  rw [probeBit,phaseAt_eq]
  have pre : ({op := 12} : Pattern p).mask w b (pos y) 0 (pos j) =
      Packed.Tick.signal t.2.2.val (.inl (some .lanePre)) j :=
    Pattern.mask_eq _ y .lanePre rfl _ j
  have post : ({op := 13} : Pattern p).mask w b (pos y) 0 (pos j) =
      Packed.Tick.signal t.2.2.val (.inl (some .lanePost)) j :=
    Pattern.mask_eq _ y .lanePost rfl _ j
  rw [pre,post]
  rcases t with ⟨⟨_|_,_|⟨_|a,ha⟩⟩,i,n⟩ <;>
    simp only [Pulse.phase,Pulse.probe,Fintype.card_option,Fintype.card_fin,
      Rank.position_pair,Rank.position_true,Rank.position_false,Rank.position_some,
      Rank.position_none,Rank.position_fin,nilSignal] <;>
    split_ifs <;> first | contradiction | omega | rfl

def response (w b y j h : ℕ) : Kind p → Bool
  | .idle => carry b j h 0 0 false
  | .emit m =>
    if tickAt b h = 0 then m.ordinary w b y 0 j h else carry b j h 1 0 false
  | .lane =>
    if tickAt b h = 0 then ({op := 10} : Pattern p).ordinary w b y 0 j h
    else if tickAt b h = 1 then ({op := 11} : Pattern p).ordinary w b y 0 j h
    else if tickAt b h = 2 then probeBit p w b y j h else carry b j h 3 0 true

theorem response_eq (op : Opcode p) (y : Packed.Tick.Triple w) (j : Channel p w u b)
    (t : Pulse.Time b) :
    response w b (pos y) (pos j) (pos t) (kind op) =
      Packed.Tick.signal t.2.2.val (Pulse.route (phase t.1) t.2.1.val (none,none) false (localAt op y)) j := by
  generalize hk : kind op = key
  generalize he : localAt (u:=u) op y = cmd
  have ok := fits (u:=u) op y
  rw [hk,he] at ok
  cases ok with
  | idle =>
    rw [response,carry_eq]
    rfl
  | localGate m g hh =>
    rw [response,tickAt_eq]
    cases hi : t.2.1.val with
    | zero => exact m.ordinary_eq y (.gate g) hh j t
    | succ n =>
      rw [ite_eq_right (by omega),carry_eq,hi]
      rfl
  | expand =>
    rw [response,tickAt_eq]
    cases hi : t.2.1.val with
    | zero => exact Pattern.ordinary_eq _ y .expand rfl j t
    | succ n =>
      rw [ite_eq_right (by omega),carry_eq,hi]
      rfl
  | lane =>
    rw [response,tickAt_eq]
    match hi : t.2.1.val with
    | 0 => exact Pattern.ordinary_eq _ y .launch rfl j t
    | 1 => exact Pattern.ordinary_eq _ y .digest rfl j t
    | 2 => exact probeBit_eq y j t
    | n+3 =>
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        carry_eq,hi]
      rfl

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
