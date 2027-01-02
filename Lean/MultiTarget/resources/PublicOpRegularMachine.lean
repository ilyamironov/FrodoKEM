import PublicOpRegularRead
import PublicOpRegularKind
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

private def whenEq {a l : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → Bool}
    (u : Counter In d v) (k : Counter In d s)
    (on : Read In d a) (off : Read In d l) :
    Read In d (fun i z r => if v i z r = s i z r then a i z r else l i z r) :=
  ((Read.same u k).chooseRead on off).congr (by intros; simp only [decide_eq_true_eq])

def ordinaryRead (m : Pattern x.p) (triple : Counter In d y) (dep : Counter In d s)
    (idx : Counter In d v) (time : Counter In d h) :
    Read In d (fun i z r =>
      m.ordinary (x.w i) (4*x.q i) (y i z r) (s i z r) (v i z r) (h i z r)) :=
  whenEq x (phaseRead x time) ((clockLimit x d).add (Counter.const 2))
    (maskRead x m triple dep idx) (Read.const false)

def probeRead (triple : Counter In d y)
    (idx : Counter In d v) (time : Counter In d h) :
    Read In d (fun i z r => probeBit x.p (x.w i) (4*x.q i) (y i z r) (v i z r) (h i z r)) :=
  let phase := phaseRead x time
  whenEq x phase (Counter.const 1)
    (maskRead x {op := 12} triple (Counter.const 0) idx)
    (whenEq x phase ((clockLimit x d).add (Counter.const 3))
      (maskRead x {op := 13} triple (Counter.const 0) idx) (Read.const false))

def responseRead (triple : Counter In d y)
    (idx : Counter In d v) (time : Counter In d h) (m : Kind x.p) :
    Read In d (fun i z r => response (x.w i) (4*x.q i) (y i z r) (v i z r) (h i z r) m) :=
  match m with
  | .idle => carryRead x idx time 0 0 false
  | .emit a => whenEq x (tickRead x time) (Counter.const 0)
      (ordinaryRead x a triple (Counter.const 0) idx time) (carryRead x idx time 1 0 false)
  | .lane =>
    let k := tickRead x time
    whenEq x k (Counter.const 0)
      (ordinaryRead x {op := 10} triple (Counter.const 0) idx time)
      (whenEq x k (Counter.const 1)
        (ordinaryRead x {op := 11} triple (Counter.const 0) idx time)
        (whenEq x k (Counter.const 2) (probeRead x triple idx time)
          (carryRead x idx time 3 0 true)))

end Reg
end Selector
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
