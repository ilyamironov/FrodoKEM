import SelectLiveStep
import MonitorLive

/-! The select case of the monitor's live body contract is equivalent to
moving one loaded computational basis state to another. Both labels have
the same instruction bits, and their padded records are related by update. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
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
open Source.Adaptive.Readout Physical

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) {t : ℕ} (coin : Coins p t) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "h₀" => PrivateCoins.eval coin
local notation "R" => Routed.Joint.programs a j (caps j) z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "load" => loaded a sz j z h₀ T
local notation "bits" => instruction a j z h₀ T
local notation "decode" => Pulse.Payload.decode (4*Q)
local notation "put" => Coherent.Synth.update W coin T z
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

private theorem sum_single {I K : Type} [Fintype I] [Fintype K] (label : I → K) (x : I) :
    sumState label (EuclideanSpace.single x 1) = Loader.vector (label x) := by
  rw [sumState,Finset.sum_eq_single x]
  · simp [Loader.vector]
  · intro y _ ne
    simp [ne]
  · simp

/-- The hardware selector sees the same instruction after this source step.
There is no need to assume a blank old record or an in-range slot. -/
theorem column (A : Pass) (i : ℕ) (user : Fin (users j)) (ct : Source.Cipher p) (idx : ℕ)
    (x : actual) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (hit : decode (bits A i x) = some (.select user ct,idx)) :
    ∃ y : actual, pad y = put (some (.select user ct,idx)) (pad x) ∧
      bits A i y = bits A i x ∧
      sumState (load A i) ((tick₀ A i).eval Z (EuclideanSpace.single x 1)) =
        Loader.vector (load A i y) := by
  rw [instruction_eq a j z h₀ T x A i ha hi,Pulse.Payload.tick _ _ _ _ _ _ hi.le] at hit
  obtain ⟨y,hy,same,step⟩ := at_height a j (caps j) z coin T A i user ct idx x hit
  refine ⟨y,hy,?_,?_⟩
  · rw [instruction_eq a j z h₀ T y A i ha hi,instruction_eq a j z h₀ T x A i ha hi,
        same,hit]
  · rw [step]
    exact sum_single _ _

/-- A basis-state specification for a physical select implementation. -/
def Direct (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    ∀ (user : Fin (users j)) (ct : Source.Cipher p) (idx : ℕ),
    decode (bits A i x) = some (.select user ct,idx) →
    ∀ y : actual, pad y = put (some (.select user ct,idx)) (pad x) →
    bits A i y = bits A i x →
    V (Loader.vector (load A i x)) = Loader.vector (load A i y)

/-- The exact right side of Machine.Body, restricted to select instructions. -/
def Body (V : Unitary reg) : Prop :=
  ∀ (A : Pass), Routed.Ready (Q+Q) A → ∀ i, i < 4*Q → ∀ x : actual, live₀ A i x →
    ∀ (user : Fin (users j)) (ct : Source.Cipher p) (idx : ℕ),
    decode (bits A i x) = some (.select user ct,idx) →
    V (Loader.vector (load A i x)) =
      sumState (load A i) ((tick₀ A i).eval Z (EuclideanSpace.single x 1))

theorem direct_iff (V : Unitary reg) :
    Direct a sz j z coin T V ↔ Body a sz j z coin T V := by
  constructor
  · intro direct A ha i hi x hx user ct idx hit
    obtain ⟨y,hy,same,target⟩ := column a sz j z coin T A i user ct idx x ha hi hit
    exact (direct A ha i hi x hx user ct idx hit y hy same).trans target.symm
  · intro body A ha i hi x hx user ct idx hit y hy _
    obtain ⟨r,hr,_,target⟩ := column a sz j z coin T A i user ct idx x ha hi hit
    have inj : Function.Injective pad := Coherent.Synth.padUnique Z (R).fits
    have e : r = y := inj (hr.trans hy.symm)
    subst r
    exact (body A ha i hi x hx user ct idx hit).trans target

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
