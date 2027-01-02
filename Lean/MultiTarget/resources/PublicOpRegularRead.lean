import PublicOpRegularPattern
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
open Source (frameWidth)
open Packed.Tick (clockWidth)

private def branch {a l : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Bool}
    (u : Counter In d v) (k : Counter In d s)
    (on : Read In d a) (off : Read In d l) :
    Read In d (fun i z r => if v i z r < s i z r then a i z r else l i z r) :=
  ((Read.lt u k).chooseRead on off).congr (by intros; simp only [decide_eq_true_eq])

def headerRead (m : Pattern x.p) (u : Counter In d v) :
    Read In d (fun i z r => m.header (v i z r)) :=
  ((Read.truncate (2*frameWidth x.p) u).map (fun a => m.header a.val)).congr (by
    intro i z r _
    simp only [cap]
    rcases le_total (v i z r) (2*frameWidth x.p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,m.header_out _ le_rfl,m.header_out _ h])

def getTarget (j : Counter In d y) :
    Counter In d (fun i z r => phaseAt (x.w i) (y i z r)) :=
  let e := Address.number x d (Expr.w+1)
  j.div (e.mul e)

def getLeft (j : Counter In d y) :
    Counter In d (fun i z r => tickAt (x.w i) (y i z r)) :=
  let e := Address.number x d (Expr.w+1)
  (j.mod (e.mul e)).div e

def getRight (j : Counter In d y) :
    Counter In d (fun i z r => recordAt (x.w i) (y i z r)) :=
  let e := Address.number x d (Expr.w+1)
  (j.mod (e.mul e)).mod e

def cursorTest (m : Pattern x.p) (triple : Counter In d y) (j : Counter In d v) :
    Read In d (fun i z r => m.cursor (x.w i) (phaseAt (x.w i) (y i z r))
      (tickAt (x.w i) (y i z r)) (recordAt (x.w i) (y i z r)) (v i z r)) :=
  let a := Read.same j (getTarget x triple)
  let b := Read.same j ((getLeft x triple).add (Address.number x d (Expr.w+1)))
  let c := Read.same j ((getRight x triple).add (Address.number x d (2*(Expr.w+1))))
  ((a.pair b).pair c).map (fun h => (m.dst && h.1.1) || (m.lhs && h.1.2) || (m.rhs && h.2))

def pinRead (m : Pattern x.p) (triple : Counter In d y) (dep : Counter In d h)
    (idx : Counter In d v) :
    Read In d (fun i z r => m.pin (x.w i) (4*x.q i) (phaseAt (x.w i) (y i z r))
      (tickAt (x.w i) (y i z r)) (recordAt (x.w i) (y i z r)) (h i z r) (v i z r)) :=
  let lim := Address.number x d (20+(Expr.b+1))
  let top := Address.number x d (20+(Expr.b+1)+3*(Expr.w+1))
  let flag := ((Read.same idx (Counter.const m.op.val)).pair
    (Read.same idx (Counter.const 0))).map (fun h => h.1 ^^ h.2)
  let timer := Read.same (idx.sub (Counter.const 20)) dep
  let targets := cursorTest x m triple (idx.sub lim)
  let literal := headerRead x m (idx.sub top)
  branch x idx (Counter.const 20) flag (branch x idx lim timer (branch x idx top targets literal))

def maskRead (m : Pattern x.p) (triple : Counter In d y)
    (dep : Counter In d h) (idx : Counter In d v) :
    Read In d (fun i z r => m.mask (x.w i) (4*x.q i) (y i z r) (h i z r) (v i z r)) :=
  let T := Address.number x d Expr.clock
  branch x idx T (Read.const false) (pinRead x m triple dep (idx.sub T))

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
