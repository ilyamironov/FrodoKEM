import WideReadSource

/-! The shadow register, the digest-bank output and the real padded
record bank determine every bit supplied to the final detector. -/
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
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) (addressWidth p)) (k : ℕ)
    (h : Tape p) (T : Table p)
    {users widths : ℕ → ℕ} (a : Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)
local notation "R" => Joint.programs a j cap v h T
local notation "E" => Physical.emptyEntry p (widths j)
local notation "H" => (2*a.uniform.time j)

def loaded (idx : Option ℕ) (y : Physical.Label p (widths j) (R).height)
    (lay : Layout v (widths j) n) : Register p n :=
  Hardware.store lay.src (initial p n) (initialSignals cx k h T a j cap v idx y)

theorem readout (base : Ietf.Primitives) (idx : Option ℕ)
    (y : Physical.Label p (widths j) (R).height) (lay : Layout v (widths j) n)
    (out : Register p n)
    (hy : prepared (run lay h T (WidePort.tapeGate (bus lay) h))
      (loaded cx k h T a j cap v idx y lay) out ≠ 0) :
    out.2 (lay.dst ()) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  let s := loaded cx k h T a j cap v idx y lay
  have free : ∀ i, s.2 (lay.tmp i) = false := by
    intro i
    exact Hardware.other lay.src (initial p n) _ _ (fun j => lay.away j i)
  have blank : s.2 (lay.dst ()) = false :=
    Hardware.other lay.src (initial p n) _ _ (lay.apart ())
  have signal : s.2 ∘ lay.src = loadPins h T a j cap v idx (Stage.pad E (R).height H y) := by
    rw [← initialSignals_ok cx k]
    exact funext fun i => Hardware.here lay.src (initial p n) _ i
  obtain ⟨_,fit⟩ := Stage.generated_fit a j cap v base h T
  exact (column h T s a j cap v idx (Stage.pad E (R).height H y) lay free signal
    blank out hy).trans (Stage.test_pad _ E _ fit (R).fits y idx)

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
