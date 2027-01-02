import WideFive
import WideCounts
import BitStreamAdaptive

/-! Binary-output machine, parsed execution, and an obstruction to a
small printer budget for the implementation with literal initialization. -/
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
open Routed.Joint (innerWidth launch)
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

open MatrixOracle.Detect
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (ins literal)
open Routed (ScriptAt)

def binary := Streamed.Target.convert (monitor a sz)

variable {X : Type} (base : X → Ietf.Primitives)

theorem binary_preservation (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    (∀ i, Streamed.Corresponds a base i (binary a sz)) ∧
    Poly (Streamed.time sz a (binary a sz) l) ∧ Poly (Streamed.space sz a (binary a sz) l) :=
  ⟨fun i => Streamed.convert_corresponds a base i _ ((preservation a sz base).1 i),
    Streamed.bounds sz a _ l h⟩

theorem output (i : ℕ) (x : X) (T : Table p) (v : Shared.Input p (U i) (C i))
    (mode : Public.Mode) :
    let m := binary a sz
    setupTest a C i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime sz a i + m.runTime (probes a i) i l j A z ≤ Streamed.time sz a m (fun _ => l) i ∧
      setupSpace sz a i + m.allocated i (probes a i) l ≤ Streamed.space sz a m (fun _ => l) i := by
  intro m
  refine ⟨Streamed.output_eq a base i m ((binary_preservation a sz base (fun _ => 0) (Poly.const 1)).1 i)
    x T v mode,?_⟩
  intro l A z j seed
  obtain ⟨ht,hs⟩ := m.limits i (probes a i) l A z j seed
  exact ⟨Nat.add_le_add_left ht _,Nat.add_le_add_left hs _⟩

theorem printer_floor (i : ℕ) (A : Oracle p) (z : PublicData p (U i) (C i)) (h : Tape p) :
    (Demand.Binary.stride p+1) * (2*BitContract.privateCount p) ≤
      10*(binary a sz).output.time i + (Demand.Binary.stride p+1)*7 := by
  have e : (monitor a sz).build i A = parseAt a sz i A :=
    funext (fun x => (generates a sz i A x).2)
  have eq : ((monitor a sz).code (probes a i) i A z).program.calls =
      2*BitContract.privateCount p := by
    change (Assembly.emit ((monitor a sz).build i A) (probes a i) z).program.calls = _
    rw [e]
    exact (counts a sz i A z h).2.2
  have bound := (monitor a sz).calls (probes a i) i A z
  rw [eq] at bound
  have le := Nat.mul_le_mul_left (Demand.Binary.stride p+1) bound
  rw [UniformGate.pass,Nat.mul_add,Nat.mul_left_comm _ 10] at le
  exact le


end
end Frodo.Security.SeedOnly.UniformGate.Wide
