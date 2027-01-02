import PublicOpTransferCode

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
variable (x : Input) {d : ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p
variable {s v l fw : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
    {ys : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Option (Reply x.p)}
    (src : Counter (PacketBits x.p x.u x.c) d s) (idx : Counter (PacketBits x.p x.u x.c) d v) (sizeCmd : Counter (PacketBits x.p x.u x.c) d l)
    (op : Opcode x.p) (y : Read (PacketBits x.p x.u x.c) d ys)

def under {f : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Zone}
    (e : Expr) (q : Zone) (a : Read In d f) :=
  (Read.lt idx (Address.number x d e)).chooseRead (Read.const q) a

def readZone : Read In d (fun i z r => zone x.p (x.w i) (x.u i) (v i z r)) :=
  let b := 3*(Expr.w+1)+Expr.u
  let t := b+Expr.reply
  let z := under x idx (Expr.w+1) Zone.target (under x idx (2*(Expr.w+1)) Zone.left
    (under x idx (3*(Expr.w+1)) .right (under x idx b .user (under x idx t .reply
      (under x idx (t+1) .skip (Read.const .latch))))))
  z.congr (by intro i z r _; simp only [decide_eq_true_eq]; rfl)

def reset (base width : Expr) : Counter (PacketBits x.p x.u x.c) d
    (fun i z r => prev (base.eval x i) (width.eval x i) (v i z r)) :=
  let one := Counter.const (input:=In) (d:=d) 1
  let start := Address.number x d base
  (((Read.same idx start).chooseCounter ((Address.number x d (base+width)).sub one))
    (idx.sub one)).congr (by intro i z r _;simp only [decide_eq_true_eq];rfl)

def zero (d : ℕ) := Item.bit (zero:=Z) G (Read.const (input:=In) (d:=d) false)
def bitFlip {f : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Bool}
    (a : Item In d Z) (flip : Read In d f) :=
  Item.lut G (flip.map fun b v _ _ => v ^^ b) a (zero x d) (zero x d)
def copy (a : Item In d Z) := bitFlip x a (Read.const false)
def localAt := Item.leaf (zero:=Z) G (src.add ((Counter.const 1).add idx))

def responseItem : Item In d Z :=
  let off := idx.sub (Address.number x d (3*(Expr.w+1)+Expr.u))
  let input := readValue (Fin (replyWidth x.p)) off
  let tap := (Counter.const 4).add (((Address.number x d (1+Expr.addr)).add off))
  let tag := tap.add (Counter.const (Fintype.card (TagPin x.p)))
  let leaf := Item.leaf (zero:=Z) G (src.add ((Counter.const 1).add
    ((Address.number x d Expr.compact).add tag)))
  let pattern := (y.pair input).map fun t => t.1.elim false fun a => a.2 t.2
  Item.choose (y.map Option.isSome) (Item.bit G pattern) leaf

def revision (b : Zone) : Item In d Z :=
  let hold := localAt x src idx
  let rotate := fun base size => copy x (localAt x src (reset x idx base size))
  match op,b with
  | .home,.target | .home,.left | .home,.right | .home,.user =>
    bitFlip x (zero x d) (cursorRead x idx)
  | .target,.target => rotate 0 (Expr.w+1)
  | .left,.left => rotate (Expr.w+1) (Expr.w+1)
  | .right,.right => rotate (2*(Expr.w+1)) (Expr.w+1)
  | .user,.user => rotate (3*(Expr.w+1)) Expr.u
  | .challenge,.reply | .submit,.reply | .decap _,.reply => copy x (responseItem x src idx y)
  | .observe,.skip => bitFlip x (Item.bit G (y.map fun a => a.elim false Prod.fst)) (Read.const true)
  | .clear,.latch => copy x (zero x d)
  | .flipBit pos,.latch =>
    bitFlip x hold (Read.same idx ((Address.number x d (3*(Expr.w+1)+Expr.u+Expr.reply+1)).add
      (Counter.const (Compact.position x.p pos).val)))
  | _,_ => copy x hold

def holdItem : Zone → Item In d Z
  | .skip => copy x (zero x d)
  | _ => copy x (localAt x src idx)

def cursorItem : Item In d Z :=
  let skip := localAt x src (Address.number x d (3*(Expr.w+1)+Expr.u+Expr.reply))
  Item.bind (readZone x idx) fun b =>
    Item.lut G (Read.const fun c v w => if c then v else w) skip
      (holdItem x src idx b) (revision x src idx op y b)

end Transfer
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
