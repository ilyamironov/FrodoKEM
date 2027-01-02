import SelectExecute

/-! Linear semantics for a select stage. The two pieces of a live state
may have arbitrary complex amplitudes, and they are recombined coherently. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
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

section
variable {I K : Type} [Fintype I] [Fintype K]

/-- Keep the coordinates satisfying a predicate, with no normalization. -/
def part (P : I → Prop) (v : State I) : State I :=
  WithLp.toLp 2 fun i => if P i then v i else 0

private def encode (label : I → K) : State I →ₗ[ℂ] State K where
  toFun := sumState label
  map_add' := by
    intro x y
    simp only [sumState,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [sumState,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,
      RingHom.id_apply]

open private SelectLive.sum_single from SelectLive

private theorem on_support (label : I → K) (V : Unitary K) (U : Unitary I)
    (v : State I) (cols : ∀ i, v i ≠ 0 →
      V (Loader.vector (label i)) = sumState label (U (EuclideanSpace.single i 1))) :
    V (sumState label v) = sumState label (U v) := by
  have expand : v = ∑ i, v i • EuclideanSpace.single i (1:ℂ) := by
    ext i
    simp [Pi.single_apply]
  change V (encode label v) = encode label (U v)
  rw [expand,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul,map_smul,map_smul,map_smul]
  by_cases hi : v i = 0
  · rw [hi,zero_smul,zero_smul]
  · apply congrArg (v i • ·)
    change V (sumState label (EuclideanSpace.single i 1)) = _
    rw [SelectLive.sum_single]
    exact cols i hi

private theorem split_action (label : I → K) (V : Unitary K) (U : Unitary I)
    (P : I → Prop) (v : State I)
    (yes : ∀ i, v i ≠ 0 → P i →
      V (Loader.vector (label i)) = sumState label (U (EuclideanSpace.single i 1)))
    (no : ∀ i, v i ≠ 0 → ¬ P i →
      V (Loader.vector (label i)) = Loader.vector (label i)) :
    V (sumState label v) = sumState label (U (part P v) + part (fun i => ¬ P i) v) := by
  have left := on_support label V U (part P v) (by
    intro i hi
    by_cases hit : P i
    · exact yes i (by simpa [part,hit] using hi) hit
    · simp [part,hit] at hi)
  have right := on_support label V (LinearIsometryEquiv.refl ℂ _) (part (fun i => ¬ P i) v) (by
    intro i hi
    by_cases hit : P i
    · simp [part,hit] at hi
    · change _ = sumState label (EuclideanSpace.single i 1)
      rw [SelectLive.sum_single]
      exact no i (by simpa [part,hit] using hi) hit)
  have split : v = part P v + part (fun i => ¬ P i) v := by
    ext i
    by_cases hit : P i <;> simp [part,hit]
  change V (encode label v) = encode label (U (part P v) + part (fun i => ¬ P i) v)
  conv_lhs => rw [split,map_add,map_add]
  rw [map_add]
  exact congrArg₂ (· + ·) left right

end
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "h₀" => h
local notation "R" => Routed.Joint.programs a j (caps j) z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "load" => loaded a sz j z h₀ T
local notation "bits" => instruction a j z h₀ T
local notation "decode" => Pulse.Payload.decode (4*Q)
local notation "reg" => AddressWire.Space p (placeWidth a sz j+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))

/-- The selected subspace is determined by the instruction actually
loaded on each source label, so it may depend on history. -/
def selected (A : Pass) (i : ℕ) (x : actual) : Prop :=
  ∃ user ct idx, decode (bits A i x) = some (.select user ct,idx)

/-- Apply one whole source tick to the selected component and leave its
complement unchanged. The input need only be supported on live labels. -/
theorem Correct.superposition {V : Unitary reg} (ok : Correct a sz j z h T V)
    (A : Pass) (ha : Routed.Ready (Q+Q) A) (i : ℕ) (hi : i < 4*Q)
    (v : State actual) (hv : ∀ x, v x ≠ 0 → live₀ A i x) :
    V (sumState (load A i) v) = sumState (load A i)
      ((tick₀ A i).eval Z (part (selected a j z h T A i) v) +
       part (fun x => ¬ selected a j z h T A i x) v) := by
  apply split_action
  · rintro x hx ⟨user,ct,idx,hit⟩
    exact ok.1 A ha i hi x (hv x hx) user ct idx hit
  · intro x hx miss
    exact ok.2 A ha i hi x (hv x hx) (fun user ct idx hit => miss ⟨user,ct,idx,hit⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectScan
