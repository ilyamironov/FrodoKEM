import PublicOpChannel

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
open Readout.Packed.Tick (Channel Cell layer cardChannel)
open Readout.Packed (row)
open Joint.Switch.Focus.Guard (choose_val)
local notation "Ch" i:max => Channel x.p (x.w i) (x.u i) (4*x.q i)
local notation "K" i:max n:max => Cell x.p (x.w i) (x.u i) (x.c i) (4*x.q i) n
local notation "B" i:max n:max => WireBit x.p (x.w i) (x.u i) (x.c i) n

structure StateRows (x : Input) [∀ i, NeZero (x.u i)] (d : ℕ) (op : Source.Opcode x.p) where
  item : ∀ {s l v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ},
    Counter (PacketBits x.p x.u x.c) d s → Counter (PacketBits x.p x.u x.c) d l →
    Counter (PacketBits x.p x.u x.c) d v → Item (PacketBits x.p x.u x.c) d (missing x.p)
  correct : ∀ {s l v : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (src : Counter (PacketBits x.p x.u x.c) d s) (n : Counter (PacketBits x.p x.u x.c) d l)
    (idx : Counter (PacketBits x.p x.u x.c) d v)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ), r.length = d →
    ∀ (j : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)), v i z r = Rank.position j →
      (item src n idx).val i z r = plan x.p (Device.consecutive (s i z r)) (row (rows z) op j)

variable {op : Source.Opcode x.p}

def cellItem (b : StateRows x d op) (a : Routes x (d+2) op)
    (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v) :=
  let width := regCounter x n
  Item.choose (Read.lt idx width) (b.item src n idx) (signalItem x a src n (idx.sub width))

theorem cell_eq (b : StateRows x d op) (a : Routes x (d+2) op)
    (src : Counter In d s) (n : Counter In d l) (idx : Counter In d v)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (j : K i (l i z r)) (hj : v i z r = Rank.position j) :
    (cellItem x b a src n idx).val i z r = plan x.p (Device.consecutive (s i z r))
      (layer (rows z) op j) := by
  rw [cellItem,choose_val]
  simp only [decide_eq_true_eq]
  cases j with
  | inl j =>
    have lt := Rank.position_lt j
    rw [register_size] at lt
    rw [ite_eq_left (hj.symm ▸ lt : v i z r < _),layer,plan_extend]
    exact b.correct src n idx i z r hr j hj
  | inr j =>
    rw [Rank.position_inr,register_size] at hj
    rw [ite_eq_right (by omega)]
    exact signal_eq x a src n (idx.sub (regCounter x n)) i z r hr j (by
      rw [hj,Nat.add_sub_cancel_left])

def layerReader (b : StateRows x (d+2) op) (a : Routes x (d+2+2) op) (n : Counter In d l) :
    Formula.Batch.Reader G In d Z (fun i z r => advance (x.w i) (x.q i) z (l i z r) op) := by
  let size := (regCounter x n).add (Address.number x d (Expr.clock+Expr.payload))
  refine Formula.Batch.ranged (size.congr ?_) ?_
    (fun src => cellItem x b a src (n.weakenBy 2) (cur x d)) ?_
  · intro i z r _
    change _ = Fintype.card (K i (l i z r))
    rw [Fintype.card_sum,register_size,cardChannel]
    rfl
  · intro i z r t j
    exact congrArg (t+·) (Rank.position_enum (A:=K i (l i z r)) j)
  · intro s src i z r hr j hj
    let J := K i (l i z (r.drop 2))
    exact cell_eq x b a src (n.weakenBy 2) (cur x d) i z r hr (Rank.enum J j)
      (hj.trans (Rank.position_enum j).symm)

variable {U W C : ℕ → ℕ} {p : Profile}
    (a : Source.Family p U W) (sz : Sizes U C) [∀ i, NeZero (U i)]

def remaining (d : ℕ) : Counter (PacketBits p U C) (d+2)
    (fun i z r => Layers.pending (a.code i z.1.keys).length r) :=
  let size := Joint.Switch.Focus.Guard.length a sz (d+2)
  (size.sub (Counter.const 1)).sub Layers.opcodeIndex
end Step
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
