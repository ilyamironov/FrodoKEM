import PublicGenInitial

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
open Source.Adaptive.Readout.Packed (WireBit TagPin register_size registerWidth prime)
open Source.Adaptive.Readout.Packed.Tick (Cell seed running cardTime cardPayload)
open Control.Structural (Pass)
open Formula (Item)

variable (x : Input) [∀ i, NeZero (x.u i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {v l : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "K" i:max k:max => Source.Adaptive.Readout.Packed.Tick.Cell x.p (x.w i) (x.u i) (x.c i) (4*x.q i) k
local notation "pos" => Rank.position

def seedItem (idx : Counter In d v) (sizeCmd : Counter In d l)
    {h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (clock : Counter In d h) : Item In d Z :=
  let lim := regCounter x sizeCmd
  let b := Item.bit (zero:=Z) G (Read.same idx (lim.add clock))
  Item.choose (Read.lt idx lim) (initItem x idx sizeCmd) b

theorem seedItem_eq (idx : Counter In d v) (sizeCmd : Counter In d l)
    {h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    (clock : Counter In d h) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ)
    (hr : r.length = d) (A : Pass) (t : ℕ)
    (hc : h i z r = pos (Pulse.clock (4*x.q i) A t 0))
    (b : K i (l i z r)) (hj : v i z r = pos b) :
    (seedItem x idx sizeCmd clock).val i z r =
      plan x.p (history x.p (x.w i) (x.q i) 0) (seed (Source.Adaptive.Readout.Packed.rows z)
        (Physical.emptyEntry x.p (x.w i)) (2*x.q i) (4*x.q i) A t (l i z r) b) := by
  let lim := registerWidth x.p (x.w i) (x.u i) (x.c i) (l i z r)
  change (if decide (v i z r < lim) then (initItem x idx sizeCmd).val i z r
    else Formula.bit G (decide (v i z r = lim + h i z r))) = _
  simp only [decide_eq_true_eq]
  rcases b with a | a
  · have hlt := Rank.position_lt a
    rw [register_size] at hlt
    rw [ite_eq_left (hj.symm ▸ hlt : v i z r < lim)]
    exact initItem_eq x idx sizeCmd i z r hr a hj
  · rw [Rank.position_inr,register_size] at hj
    rw [ite_eq_right (by unfold lim; omega),hj,hc]
    unfold lim
    rw [seed,plan]
    apply congrArg (Formula.bit G)
    apply Bool.eq_iff_iff.mpr
    cases a with
    | inl y =>
      simp only [running,Rank.position_inl,decide_eq_true_eq,add_right_inj]
      exact ⟨fun eq => (Rank.enum _).symm.injective (Fin.ext eq),congrArg pos⟩
    | inr y =>
      have hlt := Rank.position_lt (Pulse.clock (4*x.q i) A t 0)
      simp only [running,Rank.position_inr,decide_eq_true_eq,add_right_inj,Bool.false_eq_true]
      exact iff_false_intro (Nat.ne_of_gt (lt_of_lt_of_le hlt (Nat.le_add_right ..)))

def seedReader (sizeCmd : Counter In d l) (pass : List ℕ → Pass) (tick : List ℕ → ℕ)
    (clock : Counter In d (fun i _ r => pos (Pulse.clock (4*x.q i) (pass r) (tick r) 0))) :
    Formula.Batch.Reader G In d Z (fun i z r =>
      start (x.w i) (x.q i) z (pass r) (tick r) (l i z r)) := by
  let cellSize := (regCounter x sizeCmd).add (Address.number x d (Expr.clock+Expr.payload))
  let j := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  refine Formula.Batch.ranged (cellSize.congr ?_) ?_
    (fun _ => seedItem x j (sizeCmd.weakenBy 2) (clock.weakenBy 2)) ?_
  · intro i z r _
    exact (by
      change _ = Fintype.card (K i (l i z r))
      rw [Fintype.card_sum,register_size,Source.Adaptive.Readout.Packed.Tick.cardChannel]
      rfl)
  · intro i z r t b
    exact congrArg (t+·) (Rank.position_enum (A:=K i (l i z r)) b)
  · intro s src i z r hr b hb
    let B := K i (l i z (r.drop 2))
    exact seedItem_eq x j (sizeCmd.weakenBy 2) (clock.weakenBy 2) i z r hr
      (pass (r.drop 2)) (tick (r.drop 2)) rfl (Rank.enum B b) (hb.trans (Rank.position_enum b).symm)

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
