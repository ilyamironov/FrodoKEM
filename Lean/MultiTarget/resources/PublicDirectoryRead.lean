import PublicDirectoryLayout
import PublicDirectoryFrame
import PublicSeriesBits

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Series
open SynthReader (bits)
open SynthReader.Selector (forward Phase pass)
open Stack (bindReg under)
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
local notation "In" => PacketBits p U C
variable {d : ℕ} {v : ∀ i, Packet p (U i) (C i) → List ℕ → ℕ}
variable (i : ℕ) (z : Packet p (U i) (C i))
local notation "data" => bytes a sz i z
local notation "images" => (List.map data (keys (Q i)))
local notation "blob" => packets a sz i (MatrixOracle.serial true z)

theorem packets_eq : blob = (images).flatten :=
  ((printer a sz).generates i z).2.trans (words_eq a sz i z)

theorem split_eq : Split.split p (keys (Q i)).length blob = images := by
  have h := Split.split_eq images (frames_valid a sz i z)
  rw [List.length_map,← packets_eq] at h
  exact h

/-- Every selector, detector and startup row comes from a single run
of the finite packet machine. No initial work registers are required. -/
theorem table_eq : table a sz i (MatrixOracle.serial true z) = data := by
  funext k
  rw [table,split_eq]
  exact lookup_map data k _ (mem_keys k)

theorem framing :
    Split.time p (keys (Q i)).length blob ≤ 9 * bitBound a sz i ∧
    (Split.split p (keys (Q i)).length blob).flatten.length + (keys (Q i)).length ≤
      2 * bitBound a sz i := by
  have cost := Split.time_le images (frames_valid a sz i z)
  have size := Split.length_le images (frames_valid a sz i z)
  have len : (images).flatten.length ≤ bitBound a sz i := by
    rw [← show words a sz i z = (images).flatten from words_eq a sz i z]
    exact words_le a sz i z
  rw [List.length_map] at size cost
  rw [split_eq,packets_eq]
  exact ⟨cost.trans (Nat.mul_le_mul_left _ len), by omega⟩

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
