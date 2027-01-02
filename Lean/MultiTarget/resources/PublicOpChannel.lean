import PublicOpPlace
import PublicGenReplay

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
namespace Step
open Readout.Packed.Tick (Channel Cell keep layer cardChannel cardTime chooseTime routeBit)
open Readout.Pulse (Time phase)
open Readout (both either anyOf)
open Joint.Switch.Focus.Guard (scanAny scanBoth scanEither choose_val)
local notation "T" i:max => Time (4*x.q i)
local notation "Ch" i:max => Channel x.p (x.w i) (x.u i) (4*x.q i)
local notation "K" i:max n:max => Cell x.p (x.w i) (x.u i) (x.c i) (4*x.q i) n

theorem plan_extend {I J : Type} [Fintype I] [Rank I] [Fintype J] [Rank J] (p : Profile)
    (src : ℕ) (a : NormalForm.BitCircuit.Expr I) :
    plan p (Device.consecutive src) (Readout.Pulse.extend (J:=J) a) =
      plan p (Device.consecutive src) a := by
  induction a with
  | var i => rfl
  | bit b => rfl
  | lut f a b c ha hb hc =>
    rw [Readout.Pulse.extend,plan,ha,hb,hc]
    rfl

def channelAt (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v) :=
  wireAt x src ((regCounter x (plus x n)).add idx)

theorem channel_eq (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (j : Ch i)
    (hj : v i z r = Rank.position j) :
    (channelAt x src n idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (.var (Sum.inr j : K i (l i z r + 1))) := by
  refine wire_eq x src _ _ ?_
  rw [Rank.position_inr,register_size,← hj]

def keepItem (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v) :=
  Item.choose (Read.lt idx (Address.number x d Expr.clock)) (one x false) (channelAt x src n idx)

theorem keep_eq (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (j : Ch i)
    (hj : v i z r = Rank.position j) :
    (keepItem x src n idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (keep (k:=l i z r) (c:=x.c i) j) := by
  rw [keepItem,choose_val]
  change (if decide (v i z r < Readout.Packed.Tick.clockWidth (4*x.q i))
      then _ else _) = _
  simp only [decide_eq_true_eq,← cardTime,hj]
  cases j with
  | inl t =>
    rw [Rank.position_inl,ite_eq_left (Rank.position_lt t)]
    rfl
  | inr j =>
    rw [Rank.position_inr,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..))]
    exact channel_eq x src n idx i z r (.inr j) hj

/-- One row is indexed by the output channel and a candidate clock.
The source of a route is the prior compact register. -/
structure Routes (x : Input) (d : ℕ) (op : Source.Opcode x.p) where
  item : ∀ {s l v h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ},
    Counter (PacketBits x.p x.u x.c) d s → Counter (PacketBits x.p x.u x.c) d l →
    Counter (PacketBits x.p x.u x.c) d v → Counter (PacketBits x.p x.u x.c) d h →
    Item (PacketBits x.p x.u x.c) d (missing x.p)
  correct : ∀ {s l v h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter (PacketBits x.p x.u x.c) d s) (n : Counter (PacketBits x.p x.u x.c) d l)
    (idx : Counter (PacketBits x.p x.u x.c) d v) (time : Counter (PacketBits x.p x.u x.c) d h)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ), r.length = d →
    ∀ (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Time (4*x.q i)),
      v i z r = Rank.position j → h i z r = Rank.position t →
      (item src n idx time).val i z r = plan x.p (Device.consecutive (s i z r))
        (routeBit (k:=l i z r) (rows z) t.2.2.val (phase t.1) j t.2.1.val op)

variable {op : Source.Opcode x.p}

def timeItem (a : Routes x d op) (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) (time : Counter In d h) :=
  Item.both G (channelAt x src n time) (a.item src n idx time)

theorem time_eq (a : Routes x d op) (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) (time : Counter In d h)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (j : Ch i) (t : T i) (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t) :
    (timeItem x a src n idx time).val i z r = plan x.p (Device.consecutive (s i z r))
      (chooseTime (k:=l i z r) (rows z) op j t) := by
  unfold timeItem chooseTime
  apply scanBoth (channel_eq x src n time i z r (.inl t) ht)
  rw [plan_extend]
  exact a.correct src n idx time i z r hr j t hj ht

def signalItem (a : Routes x (d+2) op) (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) :=
  Item.either G (keepItem x src n idx) (Item.both G (onReg x src)
    (Item.vector G (Address.number x d Expr.clock)
      (timeItem x a src.weaken.weaken n.weaken.weaken idx.weaken.weaken (cur x d))))

theorem signal_eq (a : Routes x (d+2) op) (src : Counter In d s) (n : Counter In d l)
    (idx : Counter In d v) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (hr : r.length = d) (j : Ch i) (hj : v i z r = Rank.position j) :
    (signalItem x a src n idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (layer (k:=l i z r) (rows z) op (.inr j)) := by
  rw [layer]
  refine scanEither (keep_eq x src n idx i z r j hj) (scanBoth ?_ ?_)
  · exact wire_eq x src (Counter.const 0) _ rfl
  refine scanAny ?_ ?_
  · rw [cardTime]
    rfl
  intro t
  exact time_eq x a src.weaken.weaken n.weaken.weaken idx.weaken.weaken (cur x d)
    i z (_::Rank.position t::r) (by simp [hr]) j t hj rfl
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
