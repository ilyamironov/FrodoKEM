import PublicGenSeed
import PublicGenCursor
import PublicGenClock
import PublicGenTag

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


def tagBase := 1 + Expr.compact

def tagsCounter (sizeCmd : Counter In d l) : Counter In d (fun i z r => tagsWidth x.p (l i z r)) :=
  let two := Counter.const (input:=In) (d:=d) 2
  let r := ((two.mul sizeCmd).add two).mul (Address.number x d Expr.tag)
  r.congr (by intros; rfl)

def regCounter (sizeCmd : Counter In d l) : Counter In d (fun i z r =>
    registerWidth x.p (x.w i) (x.u i) (x.c i) (l i z r)) :=
  let a := (Counter.const (input:=In) (d:=d) 1).add ((Address.number x d Expr.compact).add ((tagsCounter x sizeCmd).add
    ((sizeCmd.add (Counter.const 1)).add (Address.number x d (1+
      (Expr.u*Expr.c+(Expr.u*Expr.c+Expr.answer)))))))
  a.congr (by intros; rfl)

def initItem (idx : Counter In d v) (sizeCmd : Counter In d l) : Item In d Z :=
  let one := Counter.const (input:=In) (d:=d) 1
  let base := Address.number x d tagBase
  let bottom := base.add (tagsCounter x sizeCmd)
  let stop := bottom.add (sizeCmd.add one)
  let here := stop.add one
  let hi := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) true)
  let lo := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) false)
  let cur := Item.bit G (cursorRead x (idx.sub one))
  let tags := tagItem x (idx.sub base)
  let slot := (idx.sub here).mod (Address.number x d Expr.c)
  let active := Item.bit G (Read.same slot (Counter.const 0))
  let num := Item.choose (Read.lt idx (here.add (Address.number x d (Expr.u*Expr.c)))) active lo
  let test := Item.choose (Read.lt idx stop) lo (Item.choose (Read.lt idx here) hi num)
  Item.choose (Read.lt idx one) hi (Item.choose (Read.lt idx base) cur
    (Item.choose (Read.lt idx bottom) tags test))

theorem initItem_eq (idx : Counter In d v) (sizeCmd : Counter In d l) (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (hr : r.length = d)
    (b : WireBit x.p (x.w i) (x.u i) (x.c i) (l i z r)) (hj : v i z r = Rank.position b) :
    (initItem x idx sizeCmd).val i z r =
      plan x.p (history x.p (x.w i) (x.q i) 0) (prime (Source.Adaptive.Readout.Packed.rows z)
        (Physical.emptyEntry x.p (x.w i)) none (2*x.q i) (l i z r) b) := by
  let off := idx.sub (Address.number x d tagBase)
  refine Eq.trans ?_ (initPlan_eq (q:=x.q i) z b (v i z r) hj
    (cursorBit (x.w i) (v i z r-1)) ((tagItem x off).val i z r)
    (cursorRead_eq x (idx.sub (Counter.const 1)) i z r) (tagItem_eq x off i z r hr))
  let j := v i z r
  let base := 1+Compact.wires x.p (x.w i) (x.u i)
  let bottom := base+tagsWidth x.p (l i z r)
  let stop := bottom+(l i z r+1)
  let bit := Formula.bit G
  change (if decide (j < 1) then bit true else
    if decide (j < base) then bit (cursorBit (x.w i) (j-1)) else
    if decide (j < bottom) then (tagItem x off).val i z r else
    if decide (j < stop) then bit false else
    if decide (j < stop+1) then bit true else
    if decide (j < stop+1+x.u i*x.c i) then bit (decide ((j-(stop+1))%x.c i = 0))
    else bit false) = _
  simp only [decide_eq_true_eq]
  rfl

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
