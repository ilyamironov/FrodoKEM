import MonitorEnd

/-! Empty emitted programs at arbitrary printer clocks. The selector still
runs in both directions on every scheduled tick. Its intervening gate
list is empty, including for coefficient-based execution. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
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
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p (widths j)
local notation "d" => placeWidth a sz j
local notation "rounds" => fun i => 2^logWindow (UniformGate.probes a i)

theorem idle_tick (silent : a.code j z.1.keys = []) (A : Pass) (i : ℕ)
    (v : State (Label p (widths j) (R).height)) :
    (Control.Structural.tick (R).tree (R).height A i).eval Z v = v := by
  have noOps : Source.Adaptive.Readout.output a j z.1.keys = [] :=
    (a.generated j z.1.keys).2.trans silent
  ext x
  rw [← Coherent.row a j (caps j) z h T A i x v,noOps]
  rfl

private theorem sum_single {I K : Type} [Fintype I] [Fintype K] (label : I → K) (x : I) :
    sumState label (EuclideanSpace.single x 1) = Loader.vector (label x) := by
  rw [sumState,Finset.sum_eq_single x]
  · simp [Loader.vector]
  · intro y _ ne
    simp [ne]
  · simp

theorem idle_body (silent : a.code j z.1.keys = []) {f : AddressWire.Mode p d}
    (ex : Executes h T f) : Body a sz (noTicks a sz) j z h T f := by
  intro A _ i _ y _
  rw [idle_tick a j z h T silent,sum_single]
  change gate h T (f []) _ = _
  rw [ex.empty]
  rfl

theorem idle_executes (silent : ∀ i keys, a.code i keys = []) :
    ExecutesBody a sz (noTicks a sz) where
  ideal i pkt tape table :=
    idle_body a sz i pkt tape table (silent i _) (logical tape table _)
  seeded i pkt {_} coin table :=
    idle_body a sz i pkt _ table (silent i _) (physical coin table _)

/-- This family can make any number of source printer transitions and
runs all five generated blocks. No instruction circuit premise remains. -/
theorem idle_verified {Y : Type} (base : Y → Ietf.Primitives)
    (silent : ∀ i keys, a.code i keys = []) :
    let m := noTicks a sz
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz m i)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz m (fun _ => 0)) ∧ Poly (space a sz m (fun _ => 0))) ∧
    (Poly (time a sz m rounds) ∧ Poly (space a sz m rounds)) :=
  verified a sz (noTicks a sz) base (idle_executes a sz silent)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
