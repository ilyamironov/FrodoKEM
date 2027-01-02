import PulseProgram
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)

variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    (l : ℕ) [NeZero (users l)] (cap : ℕ) [NeZero cap]

def All (k r : ℕ) :=
  ∀ v : Packet p (users l) cap, Bank v (work l) (a.uniform.time l) k r

variable (hk : allowance p (work l) (users l) cap (a.uniform.time l) ≤ k)
  (lib : All a l cap k r)

def compile (hk : allowance p (work l) (users l) cap (a.uniform.time l) ≤ k)
    (lib : All a l cap k r) : Stage.Steps a l cap k := fun v A i =>
  (step v (Source.Adaptive.Readout.output a l v.1.keys) A i
    (output_le a l v.1.keys) hk (lib v)).map Op.localGate

include hk lib in
theorem compile_length (v : Packet p (users l) cap) (A : Pass) (i : ℕ) :
    (compile a l cap hk lib v A i).length ≤ rate p (work l) (users l) cap (a.uniform.time l) r := by
  rw [compile,List.length_map]
  exact step_size _ _ _ _ _ _ _

variable (base : Ietf.Primitives)
include base hk lib in
theorem columns : Stage.Columns a l cap k (compile a l cap hk lib) := by
  intro v h T
  dsimp only [ColumnsAt]
  intro A ha i hi x _
  let R := programs a l cap v h T
  let q := a.uniform.time l
  let w := work l
  let E := Stage.empty p w
  let xs := Source.Adaptive.Readout.output a l v.1.keys
  obtain ⟨s,fit⟩ := Stage.generated_fit a l cap v base h T
  have go := step_ok v xs (output_le a l v.1.keys) hk A i h T (lib v) ha hi
  have matchT : target v xs h T w = R.tree := by
    change (Transport.realize (Stage.context v h T) (Source.Adaptive.program a l cap v.1.keys T (splitTape p h).1) []).lower (Stage.blank p) = _
    rw [Source.Adaptive.generated]
    rfl
  rw [matchT] at go
  have together := nest (pad_tick E R.tree fit R.fits A i) go
  have eq : (fun x => Detect.extend (rawFrame h T w q k x)) ∘
      Stage.pad E R.height (2*q) = (frame h T w q k R.fits).label :=
    funext fun y => raw_pad_eq h T R.fits y
  rw [eq] at together
  exact gateColumn _ h T (frame_inj h T w q k R.fits) _ _ together x

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
