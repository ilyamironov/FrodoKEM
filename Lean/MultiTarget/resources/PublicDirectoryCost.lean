import PublicParseTotal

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
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
variable (i : ℕ) (z : Packet p (U i) (C i))
local notation "X" => ofFamily a sz
local notation "blob" => packets a sz i (MatrixOracle.serial true z)

def spentParsing :=
  Split.time p (keys (Q i)).length blob + accessSpent a sz i z +
    parseAll a sz i z (decodeWork p)

def liveParsing :=
  ((Split.split p (keys (Q i)).length blob).flatten.length + (keys (Q i)).length) +
    accessLive a sz i z + parseAll a sz i z (decodeMemory p)

theorem parsed_bounds :
    spentParsing a sz i z ≤ Expr.directoryTime.eval X i ∧
    liveParsing a sz i z ≤ Expr.directorySpace.eval X i := by
  have time := parse_bound a sz i z (decodeWork p) Expr.decodeTime
    (fun n t xs hw h => (Expr.reader_bill X i xs hw h).1)
  have mem := parse_bound a sz i z (decodeMemory p) Expr.decodeCells
    (fun n t xs hw h => (Expr.reader_bill X i xs hw h).2)
  have ⟨ht,hs⟩ := framing a sz i z
  rw [← Envelope.exact_bound] at ht hs
  have ⟨atime,aspace⟩ := Envelope.directory a sz i z
  erw [← Expr.comparisons_eq X i] at atime
  erw [← Expr.cells_eq X i] at aspace
  rw [← Expr.outputCap_eq] at ht hs
  exact ⟨Nat.add_le_add (Nat.add_le_add ht atime) time, Nat.add_le_add (Nat.add_le_add hs aspace) mem⟩

theorem parsed_power (m : ℕ) (h : Expr.Covers X i m) :
    spentParsing a sz i z ≤ 59522434782328236572776638576828219571200 * m^44 ∧
    liveParsing a sz i z ≤ 14880608695582059107511921868297232353864 * m^44 := by
  obtain ⟨ht,hs⟩ := parsed_bounds a sz i z
  obtain ⟨t,s⟩ := Expr.directory_limit X i m h
  exact ⟨ht.trans t,hs.trans s⟩

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
