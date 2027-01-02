import MonitorDataWires
import MonitorDataTick

/-! Uniform compilation of T gates with dynamic target selection. The same
printed program works for all ideal tapes and all coefficient vectors. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical GHS5

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "d" => placeWidth a sz j
local notation "rounds" => fun i => 2^logWindow (UniformGate.probes a i)

local notation "X" => PublicGen.ofFamily a sz
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "pos" => PublicGen.Expr.eval X (targetOffset p) j
local notation "start" => PublicGen.Expr.eval X (dataOffset p) j
local notation "at₀" => PublicGen.Traces.wire d
local notation "L" => loaded a sz j z h T

private theorem scaled {I K : Type} [Fintype I] [Fintype K]
    (label : I → K) (x : I) (v : ℂ) :
    sumState label (v • EuclideanSpace.single x 1) = v • Loader.vector (label x) := by
  rw [sumState,Finset.sum_eq_single x]
  · simp [Loader.vector]
  · intro y _ ne
    simp [ne]
  · simp

theorem data_body (ok : ∀ op ∈ a.code j z.1.keys, supports op) :
    Body a sz (engine a sz) j z h T AddressWire.run := by
  intro A ha i hi x _
  let v := L A i x
  have e := stripe_column h T (target_before a sz j) (data_end a sz j) v
    (last_clean a sz j z h T A i x)
  have weight_eq :
      (∏ k : Fin (W+1), phaseBit (v.2.2 (at₀ (pos+k.val))) (v.2.2 (at₀ (start+k.val)))) =
      weight (4*Q) (active a j z h T A i x) x := by
    refine Finset.prod_congr rfl ?_
    intro k _
    dsimp only [v]
    rw [target_read,data_read,instruction_eq a j z h T x A i ha hi]
    rfl
  rw [tick_at a j z h T ok,scaled]
  rw [weight_eq] at e
  exact e

theorem data_seeded {t : ℕ} (c : Coins p t) (ok : ∀ op ∈ a.code j z.1.keys, supports op) :
    Body a sz (engine a sz) j z (PrivateCoins.eval c) T (AddressWire.seeded c) := by
  have same : gate (PrivateCoins.eval c) T (AddressWire.seeded c ((engine a sz).code j z)) =
      gate (PrivateCoins.eval c) T (AddressWire.run ((engine a sz).code j z)) :=
    stripe_physical T c d pos start (W+1)
  intro A ha i hi x hx
  rw [same]
  exact data_body a sz j z _ T ok A ha i hi x hx

theorem executes (ok : ∀ i keys, ∀ op ∈ a.code i keys, supports op) :
    ExecutesBody a sz (engine a sz) where
  ideal i pkt tape table := data_body a sz i pkt tape table (ok i _)
  seeded i pkt {_} coin table := data_seeded a sz i pkt table coin (ok i _)

/-- T gates, cursor operations, latch edits and challenges at arbitrary
source widths. No implementation or printer hypotheses are required. -/
theorem phase_verified {Y : Type} (base : Y → Ietf.Primitives)
    (ok : ∀ i keys, ∀ op ∈ a.code i keys, supports op) :
    let m := engine a sz
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz m i)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz m (fun _ => 0)) ∧ Poly (space a sz m (fun _ => 0))) ∧
    (Poly (time a sz m rounds) ∧ Poly (space a sz m rounds)) :=
  verified a sz (engine a sz) base (executes a sz ok)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
