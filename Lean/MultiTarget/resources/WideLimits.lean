import WideMeter
import WideBinary

/-! End-to-end time, space and semantics of the binary compiler.
The scale contains the input sizes and the probe window. All six
generator costs are explicit in the pointwise theorem. -/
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

open BitContract (size Allowed ceiling)
variable {X : Type} (base : X → Ietf.Primitives)

theorem bit_limits (i : ℕ) (x : X) (T : Table p) (v : Shared.Input p (U i) (C i))
    (mode : Public.Mode) :
    let m := binary a sz
    let cap := Meter.limit (size (caps:=C) a i) (Meter.total a sz m i)
    setupTest a C i (base x) (fun j => (v.keys j.1,T,v.digest,v.fallback j.1))
      v.salt v.aux v.body v.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) v).output T mode ∧
    ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime sz a i + m.runTime (probes a i) i l j A z ≤ cap.time ∧
      setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space :=
  ⟨(output a sz base i x T v mode).1,Meter.bit_bound a sz _ i⟩

theorem fixed_limits :
    let m := binary a sz
    (∀ i, Streamed.Corresponds a base i m) ∧
    ∃ cs : List ℕ, ∀ i, Streamed.Machines sz a m cs i ∧
      ∀ l, Allowed (probes a i) l → ∀ A z (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
        let cap := ceiling (caps:=C) a (Streamed.allowance cs) i
        setupTime sz a i + m.runTime (probes a i) i l j A z ≤ cap.time ∧
        setupSpace sz a i + m.allocated i (probes a i) l ≤ cap.space := by
  intro m
  obtain ⟨cs,ok⟩ := Meter.fixed a sz m
  exact ⟨(binary_preservation a sz base (fun _ => 0) (Poly.const 1)).1,cs,
    fun i => ⟨ok i,fun l => Streamed.execution sz a m _ i l
      (Streamed.of_machines sz a m cs i (ok i))⟩⟩

theorem scope (i : ℕ) (A : Oracle p) (z : PublicData p (U i) (C i)) (h : Tape p) :
    (Demand.Binary.stride p+1) * (2*BitContract.privateCount p) ≤
      10*Meter.total a sz (binary a sz) i + (Demand.Binary.stride p+1)*7 := by
  have hf := printer_floor a sz i A z h
  unfold Meter.total
  omega


end
end Frodo.Security.SeedOnly.UniformGate.Wide
