import FreeScriptLink
import FreeScriptCost
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (k : ℕ)
    (zero : R)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "P" => Hardware p W U Q k ℓ
local notation "D" => R × FreeDetect.Port p × P
local notation "s" => indexed a j cap z k zero

/-- Exact number of physical calls to the sampled private tape. -/
theorem indexed_calls (f : Program p D) :
    ((s f).compile (Q+Q)).program.calls = (1+8*Q)*(4*Q)*f.calls + (8*Q+2)*(2*U+2) := by
  rw [Program.weighted_calls,indexed_weight,← Program.weighted_calls,assemble_calls]

/-- Exact number of physical calls to the shared oracle after fixing a tape. -/
theorem indexed_queries (f : Program p D) (h : Tape p) :
    (((s f).compile (Q+Q)).program.lower h).queries =
      (1+8*Q)*(4*Q)*(f.lower h).queries := by
  rw [Shared.Circuit.queries,Program.weighted_lower,indexed_weight,← Program.weighted_lower _ h]
  exact assemble_queries a j cap z k zero f h

/-- Charge the complete emitted program at arbitrary private, shared,
and local prices. Costs of reading or realizing a macro can be added
to these three charges by the concrete implementation. -/
theorem indexed_limit (f : Program p D) (v x y : ℕ) :
    ((s f).compile (Q+Q)).program.weighted v x y ≤
      scriptPrice Q (f.weighted v x y)
        ((2*U+2)*v + (WideRead.Board.operations p W U cap Q + 5 - (2*U+2))*y) y :=
  (indexed_weight a j cap z k zero f v x y).trans_le
    (assemble_limit a j cap z k zero f v x y)

end
end Frodo.Security.SeedOnly.UniformGate.Free
