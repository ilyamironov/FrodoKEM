import WideTransport
import ReaderFive

/-! Unconditional correctness on all adaptive instructions. The
compatibility path retains the original controller and bank. Its
profile-dependent costs are separate from the cost of changing layout. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

def width (i : ℕ) := span p ((full p).wires a sz i + 1)
def blocks : Routed.Blocks p U C (width a sz) :=
  fun i v => pieces ((full p).blocks a sz i v)

theorem body (i : ℕ) (v : Packet p (U i) (C i)) :
    LocalBody ((full p).blocks a sz i v) := by
  refine ⟨fun b j => (full p).step_local a sz i v b j,?_⟩
  intro idx
  exact Stage.tests_local a i (C i) v idx _ ((full p).fits a sz i)

theorem checked {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    Routed.Checked a (blocks a sz) base i := by
  intro x v s aux b m
  let z : Wire.PublicData p (U i) (C i) :=
    ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,b,m⟩
  let pkt := (z,MatrixOracle.registered (ofBase p (base x)) z.keys)
  have orig := full_checked a sz base i x v s aux b m
  obtain ⟨f,ok⟩ := orig
  exact ⟨Extend.lift injective f,elementary _ _ _ _ ok (body a sz i pkt)
    (returned_launch _ _ (innerWidth p (W i) (a.uniform.time i) ((full p).room a sz i)))⟩

def parseAt (i : ℕ) (A : Oracle p) (z : Wire.PublicData p (U i) (C i)) :=
  parse (width a sz i) (Routed.words a (blocks a sz) i (z,MatrixOracle.registered A z.keys))

theorem corresponds {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    MatrixOracle.Monitor.Corresponds a base i (parseAt a sz i) := by
  intro x v s aux b m
  exact Routed.columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Source.Adaptive.timed_generated a i (C i) _ _ _) (checked a sz base i x v s aux b m)

theorem wire_bits (i : ℕ) :
    width a sz i + 1 = (full p).wires a sz i + 1 + 2 * portWidth p + 3 := by
  unfold width span
  omega

theorem wire_poly : Poly (width a sz) :=
  ((Poly.const _).add (((full p).lengths a sz).1.add (Poly.const 1))).add (Poly.const _)


end
end Frodo.Security.SeedOnly.UniformGate.Wide
