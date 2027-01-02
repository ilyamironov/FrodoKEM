import PublicOpRegularMachine
import PublicOpRegularTriple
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
variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p

open Packed.Tick (found)

def orItem (a b : Item In d Z) :=
  Item.lut G (Read.const (fun x y _ => x || y)) a b (Item.bit G (Read.const false))

def presenceItem (src : Counter In d s) : Item In d Z :=
  let atBit := fun j : ℕ => Item.leaf (zero:=Z) G
    (src.add ((Counter.const 1).add ((Address.number x d Expr.compact).add (Counter.const j))))
  orItem x (orItem x (atBit 0) (atBit 1)) (orItem x (atBit 2) (atBit 3))

theorem presenceItem_eq (src : Counter In d s) (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
    (r : List ℕ) (k : ℕ) :
    (presenceItem x src).val i z r = plan x.p (Device.consecutive (s i z r))
      (found (p:=x.p) (w:=x.w i) (u:=x.u i) (c:=x.c i) (k:=k) 0) := by
  let leaf := fun j => Formula.leaf G (s i z r + (1+(Compact.wires x.p (x.w i) (x.u i)+j)))
  let combine := fun a b => Formula.lut G (fun x y _ => x || y) a b (Formula.bit G false)
  change combine (combine (leaf 0) (leaf 1)) (combine (leaf 2) (leaf 3)) = _
  simp only [found,either,plan,Device.consecutive]
  have he (i₀ : Fin 4) :
      Rank.position (Packed.WireBit.tag (p:=x.p) (w:=x.w i) (u:=x.u i)
        (c:=x.c i) (k:=k+1) 0 (.inl i₀)) =
        1+(Compact.wires x.p (x.w i) (x.u i)+i₀.val) := by
    change 1+(Fintype.card (Fin (Compact.wires x.p (x.w i) (x.u i)))+
      (i₀.val + Fintype.card (Packed.TagPin x.p)*0)) = _
    rw [Nat.mul_zero,Nat.add_zero,Fintype.card_fin]
  simp only [he]
  rfl

def observePattern (p : Profile) : Pattern p := {op := 14,dst := true}

def observeItem (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h) :
    Item In d Z :=
  chooseItem x src (ordinaryRead x (observePattern x.p) (triIndex x d)
    ((recordRead x time).weakenBy 2) (idx.weakenBy 2) (time.weakenBy 2))

theorem observeItem_eq (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (k : ℕ)
    (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Pulse.Time (4*x.q i))
    (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t) :
    (observeItem x src idx time).val i z r = plan x.p (Device.consecutive (s i z r))
      (Packed.Tick.chooseAt (p:=x.p) (u:=x.u i) (c:=x.c i) (k:=k) fun y => Packed.Tick.signal t.2.2.val
        (Pulse.ordinary (Pulse.phase t.1) (.observe y.1)) j) := by
  apply chooseItem_eq
  intro y n
  change (observePattern x.p).ordinary (x.w i) (4*x.q i) (Rank.position y)
    (recordAt (4*x.q i) (h i z r)) (v i z r) (h i z r) = _
  rw [hj,ht,recordAt_eq]
  exact Pattern.ordinary_eq _ y (.observe y.1) rfl j t

end Reg

open Reg
variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "G" => formulaGates x.p
local notation "Z" => missing x.p

/-- Local gates, header literals, expand, transform, and idle. Each
output line is read directly from the triple of cursor indices. -/
def regularItem (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h)
    (op : Source.Opcode x.p) : Item In d Z :=
  chooseItem x src (responseRead x (triIndex x d) (idx.weakenBy 2) (time.weakenBy 2) (kind op))

theorem regularItem_eq (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h)
    (op : Source.Opcode x.p) (i : ℕ) (z : Packet x.p (x.u i) (x.c i))
    (r : List ℕ) (_hr : r.length = d) (k : ℕ)
    (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Pulse.Time (4*x.q i))
    (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t) :
    (regularItem x src idx time op).val i z r = plan x.p (Device.consecutive (s i z r))
      (Packed.Tick.regular (c:=x.c i) (k:=k) t.2.2.val (Pulse.phase t.1) j t.2.1.val op) := by
  unfold regularItem Packed.Tick.regular
  apply chooseItem_eq
  intro y n
  change Reg.response (x.w i) (4*x.q i) (Rank.position y) (v i z r) (h i z r) (kind op) = _
  rw [hj,ht]
  exact response_eq op y j t

/-- Observation either selects the measured wire or consumes one
record while forwarding the replay clock. -/
def watchItem (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h) :
    Item In d Z :=
  let test := Item.lut G (Read.const (fun a b c => if a then b else c)) (presenceItem x src)
    (observeItem x src idx time) (Item.bit G (Read.const false))
  Item.choose (Read.same (tickRead x time) (Counter.const 0)) test
    (Item.bit G (carryRead x idx time 1 1 false))

theorem watchItem_eq (src : Counter In d s) (idx : Counter In d v) (time : Counter In d h)
    (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (_hr : r.length = d) (k : ℕ)
    (j : Channel x.p (x.w i) (x.u i) (4*x.q i)) (t : Pulse.Time (4*x.q i))
    (hj : v i z r = Rank.position j) (ht : h i z r = Rank.position t) :
    (watchItem x src idx time).val i z r = plan x.p (Device.consecutive (s i z r))
      (Packed.Tick.watch (c:=x.c i) (k:=k) t.2.2.val (Pulse.phase t.1) j t.2.1.val) := by
  change (if decide (tickAt (4*x.q i) (h i z r) = 0) then
    Formula.lut G (fun a b c => if a then b else c) ((presenceItem x src).val i z r)
      ((observeItem x src idx time).val i z r) (Formula.bit G false)
    else Formula.bit G (carry (4*x.q i) (v i z r) (h i z r) 1 1 false)) = _
  rw [hj,ht,tickAt_eq,carry_eq]
  cases hi : t.2.1.val with
  | zero =>
    rw [ite_eq_left (show decide (0 = (0:ℕ)) = true from rfl),presenceItem_eq x src i z r k,
      observeItem_eq x src idx time i z r k j t hj ht,
      Packed.Tick.watch,Packed.Mux,plan,Packed.Tick.const,plan,nilSignal]
  | succ m => rfl

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
