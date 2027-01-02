import ReaderFive
import ReaderEngine
import ReaderAlternative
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
open UniformCircuit.Routine
open UniformCircuit.Routine.Streaming
namespace Focus
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
variable {u c : ℕ} [NeZero u]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

/-! Total costs for a single generator. The pointwise bounds use the
actual run, including parsing and both primitive ports. The polynomial
claim allows any polynomial number of amplification draws. -/
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

theorem priced (L : ℕ → ℕ) (n : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U n) (C n)) (j : Fin (2^L n))
    (seed : PrivateCoins.Coins p ((monitor a sz).bound n (L n))) :
    let b := monitor a sz
    let t := probes a n
    setupTime sz a n + b.runTime t n (L n) j.val A v ≤ MatrixOracle.time sz a b L n ∧
    setupSpace sz a n + b.allocated n t (L n) ≤ MatrixOracle.space sz a b L n := by
  intro b t
  rw [MatrixOracle.Schedule.runTime_eq]
  have le := b.limits n t (L n) A v j seed
  exact ⟨Nat.add_le_add_left le.1 _,Nat.add_le_add_left le.2 _⟩

theorem ports (n : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U n) (C n)) (tape : Tape p) :
    let m := Assembly.emit ((monitor a sz).build n A) (probes a n) v
    (Port.fill A v.keys).gates = U n*p.n*rowPrice p ∧
    (m.program.lower tape).queries = MatrixOracle.Circuit.expansionReads p ∧
    m.program.calls = MatrixOracle.Circuit.privateReads p := by
  have e : (monitor a sz).build n A = (full p).parseAt a sz n A :=
    funext (fun x => (emitted a sz n A x).2)
  rw [e]
  exact full_ports a sz n A v tape

/-- The counts are for the parsed output of the uniform generator, before
amplification. Neither address count has a factor for the reply width. -/
theorem batched_ports (n : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U n) (C n)) (tape : Tape p) :
    let m := Assembly.emit ((monitor a sz).build n A) (probes a n) v
    (Port.fill A v.keys).gates = U n*p.n*rowPrice p ∧
    (m.program.lower tape).queries = 2 * Fintype.card (Shared.Address p) ∧
    m.program.calls = 2 * Fintype.card (Figure5QuantumCPA.Addr p) :=
  ports a sz n A v tape

theorem all_draws {X : Type} (base : X → Ietf.Primitives)
    (L : ℕ → ℕ) (hl : Poly (fun n => 2^L n)) :
    (∀ i, MatrixOracle.Corresponds a (monitor a sz) base i) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (MatrixOracle.time sz a (monitor a sz) L) ∧
     Poly (MatrixOracle.space sz a (monitor a sz) L)) :=
  ⟨(preservation a sz base).1,a.preservation sz.polynomial.1,
    MatrixOracle.bounds sz a (monitor a sz) L hl⟩

end Focus
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
