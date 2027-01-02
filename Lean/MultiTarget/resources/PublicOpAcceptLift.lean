import PublicOpAcceptRead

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
open Packed.Tick (clockWidth cardTime coded)
open Formula (Scanned)
open private absent from PublicGenExtract
variable {p : Profile} {w u c k b : ℕ}

def lifted (p : Profile) (w u b src j : ℕ) (a : Option (Cipher p)) (pre reply : Bool) (l : ℕ) :=
  let off := Formula.bit (formulaGates p) false
  let t := j-clockWidth b
  if j < clockWidth b then off else
  Formula.lut (formulaGates p) (fun v _ _ => v ^^ decide (t < 1))
    (rawPlan p w u b src t a pre reply l) off off

theorem lifted_eq (c k src : ℕ) (j : Channel p w u b) (a : Option (Cipher p))
    (pre reply : Bool) (l : ℕ) :
    lifted p w u b src (Rank.position j) a pre reply l =
      plan p (Device.consecutive src) (liftOut (raw p w u c b k a pre reply l) j) := by
  unfold lifted
  rcases j with r|j
  · have lt := Rank.position_lt r
    rw [cardTime] at lt
    rw [Rank.position_inl,ite_eq_left lt]
    rfl
  · rw [Rank.position_inr,cardTime,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      ← absent,rawPlan_eq w u c k src]
    rfl

/-- A fixed instruction without operands sets one operation bit and,
when the history index is in range, one time bit. -/
def mark (b j op l : ℕ) :=
  let i := j-clockWidth b
  if j < clockWidth b then false else
  if i < 20 then decide (i = op) ^^ decide (i = 0) else
  if i < 20+(b+1) then decide (i-20 = l) else false

theorem mark_eq (code : Pulse.Code p w u) (op : Fin 20)
    (he : Pulse.Payload.describe code = { op := op }) (l : ℕ) (j : Channel p w u b) :
    mark b (Rank.position j) op.val l = coded (some (code,l)) b j := by
  unfold mark
  dsimp only
  rcases j with r|j
  · have lt := Rank.position_lt r
    rw [cardTime] at lt
    rw [Rank.position_inl,ite_eq_left lt]
    rfl
  rw [Rank.position_inr,cardTime,ite_eq_right (by omega),Nat.add_sub_cancel_left,coded]
  rcases j with j|j|j
  · simp only [Rank.position_inl,Rank.position_fin,
      Pulse.Payload.encode,Pulse.Payload.parts,he,Pulse.Payload.hot,Fin.ext_iff]
    erw [ite_eq_left j.isLt]
    rfl
  · simp only [Rank.position_inl,Rank.position_inr,Fintype.card_fin,Rank.position_fin]
    rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    simp [Pulse.Payload.encode,Pulse.Payload.timeBit]
  · simp only [Rank.position_inr,Fintype.card_fin]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rcases j with ⟨j,k⟩|⟨j,k⟩|j|j|j|j <;>
      simp [Pulse.Payload.encode,Pulse.Payload.parts,he]

variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (time : Counter (PacketBits x.p x.u x.c) d h)

def readLifted (a : Option (Cipher x.p)) (pre reply : Bool) :
    Scanned In d Z (fun i z r => lifted x.p (x.w i) (x.u i) (4*x.q i)
      (s i z r) (v i z r) a pre reply (h i z r)) :=
  let lim := Address.number x d Expr.clock
  let j := idx.sub lim
  let off := Scanned.bit G (zero:=Z) (Read.const (input:=In) (d:=d) false)
  let table := (Read.lt j (Counter.const 1)).map (fun b (v _ _ : Bool) => v ^^ b)
  under x idx lim off (Scanned.lut G table (readRaw x src j time a pre reply) off off)

def readMark (op : ℕ) :
    Read In d (fun i z r => mark (4*x.q i) (v i z r) op (h i z r)) :=
  let lim := Address.number x d Expr.clock
  let t := idx.sub lim
  let hi := (Read.same t (Counter.const op)).pair (Read.same t (Counter.const 0))
  let b := hi.map (fun z => z.1 ^^ z.2)
  let test := Read.same (t.sub (Counter.const 20)) time
  let tail := (Read.lt t (Address.number x d (20+(Expr.b+1)))).pair test
  let rest := ((Read.lt t (Counter.const 20)).pair (b.pair tail)).map
    (fun a => if a.1 then a.2.1 else if a.2.2.1 then a.2.2.2 else false)
  (((Read.lt idx lim).pair rest).map (fun a => if a.1 then false else a.2)).congr
    (by intros; simp only [mark,decide_eq_true_eq]; rfl)

end Accept
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
