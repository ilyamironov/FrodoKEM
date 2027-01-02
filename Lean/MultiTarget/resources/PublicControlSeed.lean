import PublicControlSeedPlan
import PublicControlSeedTag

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

open Source.Adaptive.Readout.Packed (prime register_size)
variable (x : Input) [∀ i, NeZero (x.u i)] {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {v l h : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}

namespace DetectorSeed

def thresholdRead (idx : Counter In d v) (probe : Bool) (probeNum : Counter In d h) :
    Read In d (fun i z r => threshold (if probe then some (h i z r) else none) (v i z r)) := by
  cases probe
  · exact Read.const false
  · exact ((Read.lt idx probeNum).map Bool.not).congr (by
      intro i z r _
      change (!decide (v i z r < h i z r)) = decide (h i z r ≤ v i z r)
      apply Bool.eq_iff_iff.mpr
      simp)

def item (idx : Counter In d v) (sizeCmd : Counter In d l) (probe : Bool)
    (probeNum : Counter In d h) : Item In d Z :=
  let base := Address.number x d tagBase
  let bottom := base.add (tagsCounter x sizeCmd)
  let one := Counter.const (input:=In) (d:=d) 1
  let stop := bottom.add (sizeCmd.add one)
  let init := initItem x idx sizeCmd
  let tags := tagItem x (idx.sub base)
  let early := Item.bit (zero:=Z) G (thresholdRead x (idx.sub bottom) probe probeNum)
  let final := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) (!probe))
  let last := Item.choose (Read.lt idx (stop.add one)) final init
  let cmp := Item.choose (Read.lt idx stop) early last
  Item.choose (Read.lt idx base) init (Item.choose (Read.lt idx bottom) tags cmp)

theorem item_eq (idx : Counter In d v) (sizeCmd : Counter In d l)
    (probe : Bool) (probeNum : Counter In d h)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r))
    (hj : v i z r = Rank.position b) :
    (item x idx sizeCmd probe probeNum).val i z r =
      plan x.p (detectorSrc x.p (x.w i) (x.q i) (Expr.K x i) 0)
        (prime (rows z) (Physical.emptyEntry x.p (x.w i))
          (if probe then some (h i z r) else none) (2*x.q i) (l i z r) b) := by
  let j := v i z r
  let base := 1+Compact.wires x.p (x.w i) (x.u i)
  let bottom := base+tagsWidth x.p (l i z r)
  let stop := bottom+(l i z r+1)
  let flag := if probe then some (h i z r) else none
  let init := (initItem x idx sizeCmd).val i z r
  let off := idx.sub (Address.number x d tagBase)
  let tag := (tagItem x off).val i z r
  refine Eq.trans ?_ (replace_eq (q:=x.q i) z b j hj flag (Expr.K x i) init tag
    (initItem_eq x idx sizeCmd i z r hr b hj) (tagItem_eq x off i z r flag hr))
  change (if decide (j < base) then init else
    if decide (j < bottom) then tag else
    if decide (j < stop) then Formula.bit G (threshold flag (j-bottom)) else
    if decide (j < stop+1) then Formula.bit G (!probe) else init) = _
  have e : (!probe) = decide (flag = none) := by unfold flag;cases probe <;> rfl
  rw [e]
  simp only [decide_eq_true_eq]
  rfl

end DetectorSeed

/-- Generate the entire first layer of either a probe or the terminal
detector. The clock argument counts source instructions. -/
def detectorStartReader (sizeCmd : Counter In d l) (probe : Bool)
    (probeNum : Counter In d h) :
    Formula.Batch.Reader G In d Z (fun i z r =>
      detectorStart (x.w i) (x.q i) (Expr.K x i) z
        (if probe then some (h i z r) else none) (l i z r)) := by
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  refine Formula.Batch.ranged ((regCounter x sizeCmd).congr ?_) ?_
    (fun _ => DetectorSeed.item x idx (sizeCmd.weakenBy 2) probe (probeNum.weakenBy 2)) ?_
  · intro i z r _
    exact (register_size ..).symm
  · intro i z r t b
    exact congrArg (t+·) (Rank.position_enum
      (A:=WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) b)
  · intro s src i z r hr b hb
    let B := WireBit x.p (x.w i) (x.u i) (x.c i) (l i z (r.drop 2))
    exact DetectorSeed.item_eq x idx (sizeCmd.weakenBy 2) probe (probeNum.weakenBy 2)
      i z r hr (Rank.enum B b) (hb.trans (Rank.position_enum b).symm)

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
