import WideReadPlace
import WideReadFront

/-! The complete read starts from the coded source and otherwise blank
work wires. The packet supplies no private data. Digest rows, history,
transform and selected pre-key use one fixed layout. -/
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

variable (w q k : ℕ) (z : Packet p u c) [NeZero u] (idx : Option ℕ)
    (ops : List (Opcode p)) (limit : ops.length ≤ q)

abbrev Space := Register p (width p w u c q k + 1)

def prepareOps (limit : ops.length ≤ q) :=
  let d := place p w u c q k
  (loader w q k z ++ ctrlOps d z idx ops limit) ++ trOps d z

abbrev finalLayout := detectorLayout (place p w u c q k) z

variable (h : Tape p) (T : Table p) (x : Register p (span p w q k))

def preparedPins : Register p (width p w u c q k+1) :=
  afterBoth (place p w u c q k) z idx ops (Shadow.values x (bank z.1.keys h T))
    (afterBank w q k z h T x)

theorem setup (limit : ops.length ≤ q) :
    Fetch.Pull h T (prepareOps w q k z idx ops limit) (before w u c q k x)
      (preparedPins w q k z idx ops h T x) := by
  have sig := inputs w q k z h T x
  have empty := free w q k z h T x
  exact ((loaded w q k z h T x).next (ctrl_ok _ z idx ops h T _ _ limit empty sig)).next
    (transform_ok _ z idx ops h T _ _ empty sig)

theorem setup_clean : ∀ i, (preparedPins w q k z idx ops h T x).2
    ((finalLayout w q k z).tmp i) = false :=
  detector_free _ z idx ops _ _ (free w q k z h T x)

theorem setup_blank : (preparedPins w q k z idx ops h T x).2
    ((finalLayout w q k z).dst ()) = false :=
  detector_blank _ z idx ops _ _ (blank w q k z h T x)

theorem setup_signals :
    (preparedPins w q k z idx ops h T x).2 ∘ (finalLayout w q k z).src =
      prepare k z idx ops (Shadow.values x (bank z.1.keys h T)) :=
  detector_input _ z idx ops _ _ (free w q k z h T x) (inputs w q k z h T x)

def full (limit : ops.length ≤ q) (G : Unitary (Register p (width p w u c q k+1))) :=
  (Assembly.gate h T (block (prepareOps w q k z idx ops limit))).trans
    (WideRead.run (finalLayout w q k z) h T G)

theorem full_apply (limit : ops.length ≤ q) (G : Unitary (Register p (width p w u c q k+1))) :
    prepared (full w q k z idx ops h T limit G) (before w u c q k x) =
      prepared (WideRead.run (finalLayout w q k z) h T G)
        (preparedPins w q k z idx ops h T x) := by
  let U := WideRead.run (finalLayout w q k z) h T G
  change U (prepared (Assembly.gate h T (block (prepareOps w q k z idx ops limit)))
    (before w u c q k x)) = _
  rw [(setup w q k z idx ops h T x limit).start]
  rfl

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead
