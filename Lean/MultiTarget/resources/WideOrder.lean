import WideFamily

/-! Serialize the translated case lists in their original ordinal order. -/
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
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint (innerWidth launch Pad rawWidth widthLast lastWire)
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

section
variable {Z : Type} {r : ℕ} (guard : Z → Pad p n) (row : Z → List (Local (Header p) n))

theorem ordered (E : Fin r ≃ Z) :
    ins (emit ((circuit guard row (List.ofFn E)).map Op.localGate)) =
    (List.ofFn (fun j : Fin r => ins (emit ((guarded (guard (E j)) (row (E j))).map
      Op.localGate)))).flatten := by
  simp only [Routed.Joint.Switch.circuit,ins,emit,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,
    List.flatten_flatten]
end

def part (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (t : ℕ) (j : Fin (alternatives a i)) :=
  ins (emit ((branch a sz i v A t j.val).map Op.localGate))

open private Routed.Joint.Switch.oneBranch from PulseCases

theorem portions (i : ℕ) (v : Packet p (U i) (C i)) (A : Pass) (t : ℕ) :
    ins (emit ((full p).steps a sz i v A t)) =
      (List.ofFn (part a sz i v A t)).flatten := by
  unfold Backend.steps compile Routed.Joint.Switch.step
  rw [ordered]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [part,Routed.Joint.Switch.branch,Routed.Joint.Switch.oneBranch,dite_eq_left j.isLt]


end
end Frodo.Security.SeedOnly.UniformGate.Wide
