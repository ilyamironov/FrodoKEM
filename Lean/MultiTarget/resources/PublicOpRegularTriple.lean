import PublicOpRegularRead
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
open Packed.Tick (matchesAt chooseAt)
open Formula (Scanned)

def tripCount : Counter In d (fun i _ _ => Fintype.card (Packed.Tick.Triple (x.w i))) :=
  (Address.number x d ((Expr.w+1)*((Expr.w+1)*(Expr.w+1)))).congr
    (by intros; simp only [Packed.Tick.Triple,Fintype.card_prod,Fintype.card_fin]; rfl)

def triIndex (d : ℕ) : Counter In (d+2) (fun _ _ r => atReg 1 r) :=
  Counter.reg ⟨1,by omega⟩

def matchesItem (src : Counter In d s) (tri : Counter In d y) : Item In d Z :=
  let a := Address.number x d (Expr.w+1)
  let one := Counter.const (input:=In) (d:=d) 1
  let tx := src.add (one.add (getTarget x tri))
  let lx := src.add (one.add (a.add (getLeft x tri)))
  let rx := src.add (one.add (a.add (a.add (getRight x tri))))
  Item.lut G (Read.const (fun a b c => a && b && c)) (Item.leaf G tx) (Item.leaf G lx)
    (Item.leaf G rx)

theorem matchesItem_eq (src : Counter In d s) (tri : Counter In d y) (i : ℕ)
    (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (k : ℕ)
    (t : Packed.Tick.Triple (x.w i)) (ht : y i z r = Rank.position t) :
    (matchesItem x src tri).val i z r = plan x.p (Device.consecutive (s i z r))
      (matchesAt (p:=x.p) (u:=x.u i) (c:=x.c i) (k:=k) t) := by
  let a := x.w i + 1
  let sx := s i z r
  change Formula.lut G (fun a b c => a && b && c)
    (Formula.leaf G (sx+(1+phaseAt (x.w i) (y i z r))))
    (Formula.leaf G (sx+(1+(a+tickAt (x.w i) (y i z r)))))
    (Formula.leaf G (sx+(1+(a+(a+recordAt (x.w i) (y i z r)))))) = _
  rw [ht,(tripleValues t).1,(tripleValues t).2.1,(tripleValues t).2.2]
  rfl

variable {test : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Bool}

def visitItem (src : Counter In d s) (check : Read In d test)
    (tri : Counter In d y) : Item In d Z :=
  Item.lut G (Read.const (fun a b _ => a && b)) (matchesItem x src tri)
    (Item.bit G check) (Item.bit G (Read.const false))

def chooseItem (src : Counter In d s) (check : Read In (d+2) test) : Item In d Z :=
  .ofScan (Scanned.vector G (tripCount x)
    (visitItem x (src.weakenBy 2) check (triIndex x d)).scan)

theorem chooseItem_eq (src : Counter In d s) (check : Read In (d+2) test) (i : ℕ)
    (z : Packet x.p (x.u i) (x.c i)) (r : List ℕ) (k : ℕ)
    (f : Packed.Tick.Triple (x.w i) → Bool)
    (hf : ∀ (tr : Packed.Tick.Triple (x.w i)) (n : ℕ), test i z (n :: Rank.position tr :: r) = f tr) :
    (chooseItem x src check).val i z r = plan x.p (Device.consecutive (s i z r))
      (chooseAt (p:=x.p) (u:=x.u i) (c:=x.c i) (k:=k) f) := by
  let T := Packed.Tick.Triple (x.w i)
  let body := visitItem x (src.weakenBy 2) check (triIndex x d)
  change Formula.vector G (Formula.rows (Fintype.card T) (body.val i z) r) = _
  rw [chooseAt,plan_anyOf]
  apply congrArg (Formula.vector G)
  funext j
  let tr := Rank.enum T j
  let n := Fintype.card T-1-j.val
  let a := n::j.val::r
  change Formula.lut G (fun a b _ => a && b)
    ((matchesItem x (src.weakenBy 2) (triIndex x d)).val i z a)
    (Formula.bit G (test i z a)) (Formula.bit G false) = _
  have match_eq := matchesItem_eq x (src.weakenBy 2) (triIndex x d) i z a k tr
    (Rank.position_enum (A:=T) j).symm
  have tx : test i z a = f tr := by
    have e := hf tr n
    rw [show Rank.position tr = j.val from Rank.position_enum (A:=T) _] at e
    exact e
  rw [match_eq,tx]
  rfl

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
