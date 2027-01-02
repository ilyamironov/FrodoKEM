import MonitorDataSource
import MonitorDataPrint

/-! Evaluate a source tick using the same padded record capacity as the
instruction reader, then restrict it back to the actual source height. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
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

local notation "X" => PublicGen.ofFamily a sz
local notation "W" => widths j
local notation "U" => users j
local notation "Q" => a.uniform.time j

local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "src" => Stage.context z h T
local notation "actual" => Label p W (Routed.Joint.Run.height R)

def active (A : Pass) (i : ℕ) (x : actual) :=
  Pulse.run src W ops A i (Source.Adaptive.Readout.tags (2*Q) (pad x))

theorem tick_at (ok : ∀ op ∈ a.code j z.1.keys, supports op) (A : Pass) (i : ℕ)
    (x : actual) :
    (Control.Structural.tick (R).tree (Routed.Joint.Run.height R) A i).eval Z (EuclideanSpace.single x 1) =
      weight (4*Q) (active a j z h T A i x) x • EuclideanSpace.single x 1 := by
  have opsOk : ∀ op ∈ ops, supports op := by
    rw [show ops = a.code j z.1.keys from (a.generated j z.1.keys).2]
    exact ok
  have fit := Coherent.source_fits a j (caps j) z h T Ietf.fipsPrimitives
  have injective : Function.Injective pad := Coherent.Synth.padUnique Z (R).fits
  have along := Routed.Joint.Switch.pad_tick Z (R).tree fit (R).fits A i
  have agree (r : actual) : EuclideanSpace.single (pad x) (1 : ℂ) (pad r) =
      EuclideanSpace.single x 1 r := by simp [injective.eq_iff]
  ext y
  have link := along (EuclideanSpace.single x 1) (EuclideanSpace.single (pad x) 1) agree y
  have good : phaseOutput (active a j z h T A i y) := replay_phase src _ opsOk _ _ _ _
  unfold active at good ⊢
  rw [← link,← Coherent.row a j (caps j) z h T A i (pad y),source_at _ _ _ _ (4*Q) _ good,
    agree,PiLp.smul_apply,smul_eq_mul]
  by_cases e : y = x
  · subst y
    simp only [weight,workBit,Stage.pad_visible Z x (R).fits]
  · simp [e]

private theorem stripe_cost (p : Profile) (w x y n t : ℕ) :
    AddressWire.charge t (stripe p w x y n) = 3*n ∧
    (AddressWire.run (stripe p w x y n)).weighted 1 0 0 = 0 ∧
    (AddressWire.run (stripe p w x y n)).weighted 0 1 0 = 0 := by
  induction n generalizing x y with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨cost,priv,pub⟩ := ih (x+1) (y+1)
    rw [stripe_cons,AddressWire.charge_append,AddressWire.weighted_append,
      AddressWire.weighted_append,cost,priv,pub,Nat.mul_succ,Nat.add_comm (3*n)]
    exact ⟨rfl,rfl,rfl⟩

theorem engine_cost (t : ℕ) :
    let body := (engine a sz).code j z
    AddressWire.charge t body = 3*(W+1) ∧
    (AddressWire.run body).weighted 1 0 0 = 0 ∧
    (AddressWire.run body).weighted 0 1 0 = 0 :=
  stripe_cost p d _ _ (W+1) t

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Data
