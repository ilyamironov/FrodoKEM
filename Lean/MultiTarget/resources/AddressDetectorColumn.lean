import AddressDetector
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 285000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}

variable (w u c q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (h : Tape p) (T : Table p)

open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))

theorem onBus_prepared {I K : Type} [Fintype I] [Fintype K]
    (m : K) {U : Unitary I} {V : Unitary (K × I)}
    (rel : Physical.HeaderGate.Along (Prod.mk m) U V) (x : I) (y : K × I)
    (hy : prepared V (m,x) y ≠ 0) : y.1 = m ∧ prepared U x y.2 ≠ 0 := by
  have inj : Function.Injective (Prod.mk m (β:=I)) := fun _ _ h => congrArg Prod.snd h
  have eq : ∀ i, prepared V (m,x) (m,i) = prepared U x i := by
    unfold prepared
    apply rel
    intro i
    simp
  have ex : ∃ i, (m,i) = y := by
    by_contra off
    exact hy (Physical.HeaderGate.no_escape _ inj _ _ eq (by simp [prepared]) y off)
  obtain ⟨i,rfl⟩ := ex
  exact ⟨rfl,fun hz => hy ((eq i).trans hz)⟩

section
variable {users widths : ℕ → ℕ} (a : Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)
local notation "R" => Joint.programs a j cap v h T
local notation "E" => Physical.emptyEntry p (widths j)
local notation "H" => (2*a.uniform.time j)
local notation "W" => (widths j)
local notation "Q" => (a.uniform.time j)
local notation "U" => (users j)
local notation "N" => (width p (widths j) (users j) cap (a.uniform.time j) k)

variable {t : ℕ} (coin : Coins p t)
local notation "bits₀" => AddressWire.Binary.encode (wired W Q k v idx
  (Readout.output a j (Wire.PublicData.keys (Prod.fst v))) (Readout.output_le a j (Wire.PublicData.keys (Prod.fst v))))
local notation "circuit₀" => AddressWire.compile coin (fromBits p N bits₀)
local notation "e" => Prod.mk (AddressWire.empty p) (β:=Register p (N+1))

/-- Test the actual printed and re-read circuit, at any adaptive probe
or the terminal decision. An observed output also certifies both
address buses are empty. -/
theorem wired_column (base : Ietf.Primitives) (hc : h = PrivateCoins.eval coin)
    (y : Physical.Label p W (R).height) (out : AddressWire.Space p (N+1))
    (hy : prepared ((circuit₀).run T) (e (initialLabel k h T cx a j cap v y)) out ≠ 0) :
    out.1 = AddressWire.empty p ∧ (out.2.2 (Fin.last _) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y) := by
  obtain ⟨clean,hit⟩ := onBus_prepared (AddressWire.empty p)
    (wired_along W Q k v idx (Readout.output a j (Wire.PublicData.keys (Prod.fst v)))
      (Readout.output_le a j (Wire.PublicData.keys (Prod.fst v))) coin T) (initialLabel k h T cx a j cap v y) out hy
  exact ⟨clean,physical_column k idx h T cx a j cap v base coin hc y out.2 hit⟩

end
end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
