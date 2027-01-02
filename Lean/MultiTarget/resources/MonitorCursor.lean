import MonitorIdle

/-! A nonempty sublanguage of the adaptive compiler. Cursor movements,
classical latch edits and challenges affect later controller output but
never require an intervening operation on the quantum data. The compiler
still prints the selectors and the full detector for the actual packet. -/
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

open private sum_single from MonitorIdle

/-- Instructions implemented by the classical part of the selector. -/
def controlOnly : Source.Opcode p → Prop
  | .home | .target | .left | .right | .user | .flipBit _ | .clear | .challenge => True
  | _ => False

section
variable {w u c : ℕ} [NeZero u]

theorem control_pulse (op : Source.Opcode p) (ok : controlOnly op)
    (k : Source.Adaptive.Readout.Key p w u c) (A : Pass) (i : ℕ) :
    Pulse.pulse A i op k = .inr (A,i,0) := by
  cases op <;> simp only [controlOnly] at ok
  all_goals
    unfold Pulse.pulse Source.Adaptive.dispatch
    split <;> rfl

theorem control_replay (V : Source.Adaptive.Readout.View p u c)
    (ops : List (Source.Opcode p)) (ok : ∀ op ∈ ops, controlOnly op)
    (s : Source.Adaptive.Readout.Status p w u c) (A : Pass) (i l : ℕ) :
    Pulse.replay V ops s A i l = none := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rcases s with ⟨r,t⟩ | s
    · rw [Pulse.replay,control_pulse op (ok op List.mem_cons_self)]
      exact ih (fun v hv => ok v (List.mem_cons_of_mem _ hv)) _
    · rfl
end

theorem control_tick (silent : ∀ op ∈ a.code j z.1.keys, controlOnly op) (A : Pass) (i : ℕ)
    (v : State (Label p (widths j) (R).height)) :
    (Control.Structural.tick (R).tree (R).height A i).eval Z v = v := by
  have noOps : ∀ op ∈ Source.Adaptive.Readout.output a j z.1.keys, controlOnly op := by
    rw [show Source.Adaptive.Readout.output a j z.1.keys = a.code j z.1.keys from
      (a.generated j z.1.keys).2]
    exact silent
  ext x
  rw [← Coherent.row a j (caps j) z h T A i x v,Pulse.run,control_replay _ _ noOps]
  rfl

theorem control_body (silent : ∀ op ∈ a.code j z.1.keys, controlOnly op)
    {f : AddressWire.Mode p d} (ex : Executes h T f) :
    Body a sz (noTicks a sz) j z h T f := by
  intro A _ i _ y _
  rw [control_tick a j z h T silent,sum_single]
  change gate h T (f []) _ = _
  rw [ex.empty]
  rfl

theorem control_executes (silent : ∀ i keys, ∀ op ∈ a.code i keys, controlOnly op) :
    ExecutesBody a sz (noTicks a sz) where
  ideal i pkt tape table :=
    control_body a sz i pkt tape table (silent i _) (logical tape table _)
  seeded i pkt {_} coin table :=
    control_body a sz i pkt _ table (silent i _) (physical coin table _)

/-- The hypothesis is purely syntactic. There is no bound on the number
of controls, challenges or scheduled ticks beyond the source clock. -/
theorem control_verified {Y : Type} (base : Y → Ietf.Primitives)
    (silent : ∀ i keys, ∀ op ∈ a.code i keys, controlOnly op) :
    let m := noTicks a sz
    (∀ i, MatrixOracle.Monitor.Corresponds a base i (build a sz m i)) ∧
    (Poly a.time ∧ Poly a.space) ∧
    (Poly (time a sz m (fun _ => 0)) ∧ Poly (space a sz m (fun _ => 0))) ∧
    (Poly (time a sz m rounds) ∧ Poly (space a sz m rounds)) :=
  verified a sz (noTicks a sz) base (control_executes a sz silent)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
