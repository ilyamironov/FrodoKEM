import PulseTimed
import PulseDiagonalSpace
import PulseLookup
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
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
open Assembler (ins)
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-! Exact accounting for one printer per input size. The state count is
included in total space throughout. Neither projection of the conjunction
below asserts polynomial total space for the specialized schedule. -/

theorem data_bound (L : ℕ → ℕ) (hl : Poly (fun i => 2^L i)) :
    Poly (fun i => MatrixOracle.space sz a (specialized a sz i) L i -
      states (specialized a sz i)) := by
  obtain ⟨h,hg,hb⟩ := Backend.timed_clock a sz (full p)
  exact diagonal_space sz a _ h ((full p).lengths a sz).1 hg hb L hl

theorem state_count (i : ℕ) :
    2^i ≤ states (specialized a sz i) :=
  (Backend.timed_control a sz (full p) i).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem cost_partition (L : ℕ → ℕ) (i : ℕ) :
    let s := MatrixOracle.space sz a (specialized a sz i) L i
    let c := states (specialized a sz i)
    s = c + (s-c) ∧ 2^i ≤ c :=
  ⟨(Nat.add_sub_of_le (states_le sz a _ L i)).symm,state_count a sz i⟩

def Charged (L : ℕ → ℕ) : Prop :=
  (Poly fun i => MatrixOracle.time sz a (specialized a sz i) L i) ∧
  (Poly fun i => MatrixOracle.space sz a (specialized a sz i) L i -
    states (specialized a sz i)) ∧
  (¬ Poly fun i => MatrixOracle.space sz a (specialized a sz i) L i)

theorem charged_at (L : ℕ → ℕ) (hl : Poly (fun i => 2^L i)) : Charged a sz L :=
  ⟨specialized_time a sz L hl,data_bound a sz L hl,specialized_space a sz L⟩

theorem full_specialized {X : Type} (base : X → Ietf.Primitives) :
    (∀ i, MatrixOracle.Corresponds a (specialized a sz i) base i) ∧
    (∀ i v, (specialized a sz i).words i v = (full p).tape a sz i v) ∧
    Charged a sz (fun _ => 0) ∧ Charged a sz (amplify a) :=
  ⟨specialized_corresponds a sz base,Backend.timed_output a sz (full p),
    charged_at a sz _ (Poly.const 1),charged_at a sz _ (window_poly (probes_poly a))⟩

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
