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

/-! A gate or an observation can drive a single opcode line, a single
time line, three cursor lines, and two literal headers. All other
payload fields are zero. These offsets are relative to the payload. -/
open Pulse.Payload (Pin Parts)
open Source (frameWidth frameCode)
open Packed.Tick (coded clockWidth cardTime)

structure Pattern (p : Profile) where
  op : Fin 20
  dst : Bool := false
  lhs : Bool := false
  rhs : Bool := false
  a : Bits (frameWidth p) := fun _ => false
  b : Bits (frameWidth p) := fun _ => false

def Pattern.fields (m : Pattern p) (y : Packed.Tick.Triple w) : Parts p w u :=
  { op := m.op, target := fun j => m.dst && Pulse.Payload.hot y.1 j, left := fun j => m.lhs && Pulse.Payload.hot y.2.1 j,
    right := fun j => m.rhs && Pulse.Payload.hot y.2.2 j, first := m.a, second := m.b }

def Pattern.header (m : Pattern p) (v : ℕ) : Bool :=
  if h : v < frameWidth p then m.a ⟨v,h⟩
  else if h : v - frameWidth p < frameWidth p then m.b ⟨_,h⟩
  else false

theorem Pattern.header_out (m : Pattern p) (v : ℕ) (hv : 2*frameWidth p ≤ v) :
    m.header v = false := by
  unfold Pattern.header
  split_ifs <;> first | omega | rfl

theorem Pattern.header_eq (m : Pattern p) (i : Fin 2) (j : Fin (frameWidth p)) :
    m.header (Rank.position (i,j)) = if i = 0 then m.a j else m.b j := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · simp [Pattern.header]
  · simp [Pattern.header]

def Pattern.cursor (m : Pattern p) (w t l r j : ℕ) :=
  (m.dst && decide (j = t)) || (m.lhs && decide (j = l+(w+1))) ||
    (m.rhs && decide (j = r+2*(w+1)))

theorem Pattern.cursor_eq (m : Pattern p) (y : Packed.Tick.Triple w) (i : Fin 3) (j : Fin (w+1)) :
    m.cursor w y.1.val y.2.1.val y.2.2.val (Rank.position (i,j)) =
      if i = 0 then m.dst && Pulse.Payload.hot y.1 j else if i = 1 then m.lhs && Pulse.Payload.hot y.2.1 j
        else m.rhs && Pulse.Payload.hot y.2.2 j := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · have hl : j.val ≠ y.2.1.val + (w+1) := by omega
    have hr : j.val ≠ y.2.2.val + 2*(w+1) := by omega
    simp [cursor,Pulse.Payload.hot,Fin.ext_iff,hl,hr]
  · have ht : j.val + (w+1) ≠ y.1.val := by omega
    have hr : j.val + (w+1) ≠ y.2.2.val + 2*(w+1) := by omega
    simp [cursor,Pulse.Payload.hot,Fin.ext_iff,ht,hr]
  · have ht : j.val + (w+1)*2 ≠ y.1.val := by omega
    have hl : j.val + (w+1)*2 ≠ y.2.1.val + (w+1) := by omega
    simp [cursor,Pulse.Payload.hot,Fin.ext_iff,ht,hl,mul_comm 2]

def Pattern.pin (m : Pattern p) (w b t l r h j : ℕ) :=
  if j < 20 then decide (j = m.op.val) ^^ decide (j = 0) else
  if j < 20+(b+1) then decide (j-20 = h) else
  if j < 20+(b+1)+3*(w+1) then m.cursor w t l r (j-(20+(b+1))) else
  m.header (j-(20+(b+1)+3*(w+1)))

def Pattern.mask (m : Pattern p) (w b y h j : ℕ) :=
  if j < clockWidth b then false else
  m.pin w b (phaseAt w y) (tickAt w y) (recordAt w y) h (j-clockWidth b)

theorem Pattern.pin_eq (m : Pattern p) (y : Packed.Tick.Triple w) (op : Pulse.Code p w u)
    (he : Pulse.Payload.describe op = m.fields y) (h : ℕ) (j : Pin p w u b) :
    m.pin w b y.1.val y.2.1.val y.2.2.val h (Rank.position j) =
      (Pulse.Payload.encode b (some (op,h)) j ^^ Pulse.Payload.encode b none j) := by
  unfold Pattern.pin
  rcases j with j|j|⟨i,j⟩|⟨i,j⟩|a
  · simp only [Rank.position_inl,Rank.position_fin,j.isLt,
      Pulse.Payload.encode,Pulse.Payload.parts,he,Pattern.fields,Pulse.Payload.hot,Fin.ext_iff]
    rfl
  · simp only [Rank.position_inl,Rank.position_inr,Fintype.card_fin,Rank.position_fin]
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    simp [Pulse.Payload.encode,Pulse.Payload.timeBit]
  · simp only [Rank.position_inl,Rank.position_inr,Fintype.card_fin]
    have lt := Rank.position_lt (i,j)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at lt
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      ← Nat.add_assoc, Nat.add_sub_cancel_left,cursor_eq]
    simp only [Pulse.Payload.encode,Pulse.Payload.parts,he,Pattern.fields]
    split_ifs <;> simp
  · simp only [Rank.position_inl,Rank.position_inr,Fintype.card_fin,Fintype.card_prod]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show 20+(b+1+(3*(w+1)+Rank.position (i,j))) - (20+(b+1)+3*(w+1)) =
        Rank.position (i,j) by omega,header_eq]
    simp only [Pulse.Payload.encode,Pulse.Payload.parts,he,Pattern.fields]
    split_ifs <;> simp
  · simp only [Rank.position_inr,Fintype.card_fin,Fintype.card_prod]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      header_out m _ (by omega)]
    rcases a with _|_|_|_ <;> simp [Pulse.Payload.encode,Pulse.Payload.parts,he,Pattern.fields]

theorem tripleValues (y : Packed.Tick.Triple w) :
    phaseAt w (Rank.position y) = y.1.val ∧
    tickAt w (Rank.position y) = y.2.1.val ∧
    recordAt w (Rank.position y) = y.2.2.val := by
  have ⟨a,b⟩ := split_rank y.1 y.2
  have ⟨f,g⟩ := split_rank y.2.1 y.2.2
  simp only [Fintype.card_prod,Fintype.card_fin,Rank.position_fin] at a b f g
  exact ⟨a,(congrArg (· / (w+1)) b).trans f,(congrArg (· % (w+1)) b).trans g⟩

theorem Pattern.mask_eq (m : Pattern p) (y : Packed.Tick.Triple w) (op : Pulse.Code p w u)
    (he : Pulse.Payload.describe op = m.fields y) (h : ℕ) (j : Channel p w u b) :
    m.mask w b (Rank.position y) h (Rank.position j) = coded (some (op,h)) b j := by
  unfold Pattern.mask
  rcases j with j|j
  · have lt := Rank.position_lt j
    rw [cardTime] at lt
    rw [Rank.position_inl,ite_eq_left lt]
    rfl
  · rw [Rank.position_inr,cardTime,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      tripleValues y |>.1,tripleValues y |>.2.1,tripleValues y |>.2.2]
    exact m.pin_eq y op he h j

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
