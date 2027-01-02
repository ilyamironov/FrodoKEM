import WideReadFinal

/-! On coefficient tapes the executable private port can replace the
semantic oracle for every adaptive decision, including a dummy query. -/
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

variable {z : Packet p u c} (d : Layout z w n) (h : Tape p) (T : Table p)
    (x : Packed.Decision p w u) (l r : Bool) (b : Bits (w+1)) (s : Register p n)
    {q : ℕ} (coin : Coins p q)

theorem refine_query (hc : h = PrivateCoins.eval coin)
    (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) :
    prepared (run d h T (WidePort.privateGate (bus d) coin)) s =
      prepared (run d h T (WidePort.tapeGate (bus d) h)) s :=
  (prepared_ok d h T x l r b s clean input _ (private_ok d h T x l r b s coin hc clean input)).trans
    (prepared_ok d h T x l r b s clean input _ (query_ok d h T x l r b s clean input)).symm

open Hardware QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) (addressWidth p)) (k : ℕ)
    {users widths : ℕ → ℕ} (a : Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)
local notation "R" => Joint.programs a j cap v h T
local notation "E" => Physical.emptyEntry p (widths j)
local notation "H" => (2*a.uniform.time j)

theorem physical_readout (base : Ietf.Primitives) (idx : Option ℕ)
    (y : Physical.Label p (widths j) (R).height) (lay : Layout v (widths j) n)
    (hc : h = PrivateCoins.eval coin)
    (out : Register p n)
    (hy : prepared (run lay h T (WidePort.privateGate (bus lay) coin))
      (loaded cx k h T a j cap v idx y lay) out ≠ 0) :
    out.2 (lay.dst ()) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  let s' := loaded cx k h T a j cap v idx y lay
  have free : ∀ i, s'.2 (lay.tmp i) = false := by
    intro i
    exact Hardware.other lay.src (initial p n) _ _ (fun j => lay.away j i)
  have signal : s'.2 ∘ lay.src = loadPins h T a j cap v idx (Stage.pad E (R).height H y) := by
    rw [← initialSignals_ok cx k]
    exact funext fun i => Hardware.here lay.src (initial p n) _ i
  unfold loadPins at signal
  have eq := refine_query lay h T _ _ _ _ s' coin hc free signal
  change prepared _ s' out ≠ 0 at hy
  rw [eq] at hy
  exact readout cx k h T a j cap v base idx y lay out hy

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
