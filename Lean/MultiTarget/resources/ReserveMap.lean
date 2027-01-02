import RouteLift
import MonitorEnd

/-! Clean extension with an extra register. The pullback of every column
on a padded input recovers the original amplitudes. Conversely, an installed
circuit maps the whole column into the image, without any leakage. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Control.Structural Physical Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open AddressWire.Install (Moves)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option pp.maxSteps 430
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem pull_sum {f : I → K} (inj : Function.Injective f) (g : J → I)
    (v : State J) (i : I) :
    sumState (fun y => f (g y)) v (f i) = sumState g v i := by
  simp [sumState,Pi.single_apply,inj.eq_iff]

theorem extend_sum (f : I → K) (g : J → I) (v : State J) :
    sumState f (sumState g v) = sumState (fun y => f (g y)) v := by
  ext k
  simp [sumState,Pi.single_apply]
  have distribute (i : I) : (if k = f i then ∑ y, if i = g y then v y else 0 else 0) =
      ∑ y, if k = f i then (if i = g y then v y else 0) else 0 := by
    by_cases hit : k = f i <;> simp [hit]
  simp only [distribute]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem along_iff {f : I → K} (inj : Function.Injective f)
    {U : Unitary I} {V : Unitary K} (ha : Along f U V) (i : I) (g : J → I) (v : State J) :
    V (Loader.vector (f i)) = sumState (fun y => f (g y)) v ↔
      U (Loader.vector i) = sumState g v := by
  constructor
  · intro h
    have eq := ha (Loader.vector i) (Loader.vector (f i)) (by
      intro j; simp [Loader.vector,inj.eq_iff])
    ext j
    rw [← eq,h,pull_sum inj]
  · intro h
    have col : V (Loader.vector (f i)) = sumState f (U (Loader.vector i)) := by
      unfold Loader.vector; rw [sumState,ha.column inj]
      exact Finset.sum_congr rfl (fun _ _ => by ext; simp)
    rw [col,h,extend_sum]

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j (caps j) z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "D" => placeWidth a sz j
local notation "D₁" => Route.width a sz j
local notation "e" => Route.pad a sz j
local notation "base₀" => (fun y => e (Layout.label E y))
local notation "load₀" => (fun A i y => e (loaded a sz j z h T A i y))
local notation "actual" => Label p W (Routed.Joint.Run.height R)
local notation "reg" => AddressWire.Space p (D₁+1)
local notation "tick₀" => Control.Structural.tick (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R)
local notation "live₀" => Control.Structural.live (SparseDB.right SparseDB.weight)
    (Routed.Joint.Run.tree R) (Routed.Joint.Run.height R) (2*(Q+Q))
attribute [local irreducible] placeWidth Route.pool

omit hu hc in
theorem pad_inj : Function.Injective e :=
  extend_inj (pool p U) (fun _ : Fin (dataBits p U) => false)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Reserve
