import WideReadFull

/-! Every final test and interruptible probe, on the widened sparse
label. The code depends on the packet and emitted source only. The
semantic oracle and the Horner realization share all other gates. -/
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

open Hardware

namespace Board
variable {q : ℕ}

variable (w u c q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (h : Tape p) (T : Table p)

def read (limit : ops.length ≤ q) :=
  full w q k z idx ops h T limit (WidePort.tapeGate (bus (finalLayout w q k z)) h)

def physical {t : ℕ} (limit : ops.length ≤ q) (coin : Coins p t) :=
  full w q k z idx ops (PrivateCoins.eval coin) T limit
    (WidePort.privateGate (bus (finalLayout w q k z)) coin)

open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))

def frame (le : n ≤ 2*q) :
    Assembly.Layout (Physical.cost p w n) (2*(q+q))
      (Register p (width p w u c q k + 1)) :=
  let f := BitSparse.frame cx w q k le
  ⟨before w u c q k ∘ f.label,fun x y hx hy e =>
    f.faithful x y hx hy (injective w u c q k e)⟩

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

def initialLabel (y : Physical.Label p W (R).height) :=
  (frame W U cap Q k cx (R).fits).label y

theorem read_column (base : Ietf.Primitives)
    (y : Physical.Label p W (R).height) (out : Register p (N+1))
    (hy : prepared (read W U cap Q k v idx (Readout.output a j v.1.keys) h T
        (Readout.output_le a j v.1.keys)) (initialLabel k h T cx a j cap v y) out ≠ 0) :
    out.2 (Fin.last _) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  let os := Readout.output a j v.1.keys
  let x := raw cx k (R).fits y
  let i := preparedPins W Q k v idx os h T x
  let lay := finalLayout W Q k v
  let yp : Physical.Label p W H := Stage.pad E (R).height H y
  have sig : i.2 ∘ lay.src = loadPins h T a j cap v idx yp :=
    (setup_signals W Q k v idx os h T x).trans (initialSignals_ok cx k h T a j cap v idx y)
  have clean := setup_clean W Q k v idx os h T x
  have blank := setup_blank W Q k v idx os h T x
  change prepared (read W U cap Q k v idx os h T (Readout.output_le a j v.1.keys))
    (before W U cap Q k x) out ≠ 0 at hy
  rw [read,full_apply] at hy
  obtain ⟨_,fit⟩ := Stage.generated_fit a j cap v base h T
  exact (column h T i a j cap v idx yp lay clean sig blank out hy).trans
    (Stage.test_pad _ E _ fit (R).fits y idx)

theorem physical_eq {t : ℕ} (coin : Coins p t) (hc : h = PrivateCoins.eval coin)
    (y : Physical.Label p W (R).height) :
    prepared (physical W U cap Q k v idx (Readout.output a j v.1.keys) T
      (Readout.output_le a j v.1.keys) coin) (initialLabel k h T cx a j cap v y) =
    prepared (read W U cap Q k v idx (Readout.output a j v.1.keys) h T
      (Readout.output_le a j v.1.keys)) (initialLabel k h T cx a j cap v y) := by
  let os := Readout.output a j v.1.keys
  let x := raw cx k (R).fits y
  let i := preparedPins W Q k v idx os h T x
  let lay := finalLayout W Q k v
  let yp : Physical.Label p W H := Stage.pad E (R).height H y
  have sig : i.2 ∘ lay.src = loadPins h T a j cap v idx yp :=
    (setup_signals W Q k v idx os h T x).trans (initialSignals_ok cx k h T a j cap v idx y)
  have clean := setup_clean W Q k v idx os h T x
  unfold loadPins at sig
  have eq := refine_query lay h T _ _ _ _ i coin hc clean sig
  unfold physical read
  rw [← hc]
  change prepared (full W Q k v idx os h T _ _) (before W U cap Q k x) =
      prepared (full W Q k v idx os h T _ _) (before W U cap Q k x)
  rw [full_apply,full_apply]
  exact eq

theorem physical_column (base : Ietf.Primitives) {t : ℕ}
    (coin : Coins p t) (hc : h = PrivateCoins.eval coin)
    (y : Physical.Label p W (R).height) (out : Register p (N+1))
    (hy : prepared (physical W U cap Q k v idx (Readout.output a j v.1.keys) T
      (Readout.output_le a j v.1.keys) coin) (initialLabel k h T cx a j cap v y) out ≠ 0) :
    out.2 (Fin.last _) = true ↔
      Control.Structural.test v.1.candidate (R).tree (R).height idx y := by
  rw [physical_eq k idx h T cx a j cap v coin hc y] at hy
  exact read_column k idx h T cx a j cap v base y out hy

end
end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
