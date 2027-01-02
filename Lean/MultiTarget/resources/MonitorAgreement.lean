import MonitorEnd
import SynthDistribution

/-! Compare the two executions of the printed gates on a common live layout.
No claim is needed about a raw private address away from the live subspace.
The same coefficients are used for the entire amplified trial. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private Shared.Monitor.measure_eq from SharedReadout
open private GHSFrodo.Reprogram.mass_formula from SecurityProofs.GHSFrodo.QueryPlan
variable {p : Profile}

section
variable {I K : Type} [Fintype I] [Fintype K]
    {m : Shared.Monitor p I} {n : Shared.Monitor p K} {T : Table p}

/-- Equality for each individual draw, including those never used by
the standard amplification window. -/
theorem trial_congr (ok : Hybrid.win (m.output T .once) = Hybrid.win (n.output T .once))
    (i : ℕ) : m.trial T i = n.trial T i := by
  rw [Shared.Monitor.output,Shared.Monitor.trial_win,
      Shared.Monitor.output,Shared.Monitor.trial_win] at ok
  change QROM.acceptMass m.hits (prepared (m.code.run T) m.initial) =
    QROM.acceptMass n.hits (prepared (n.code.run T) n.initial) at ok
  unfold Shared.Monitor.trial
  apply Shared.Monitor.measure_eq
  rw [Shared.Monitor.execute,Shared.Monitor.execute,Shared.Circuit.amplify_run,
    Shared.Circuit.amplify_run,GHSFrodo.Reprogram.mass_formula,GHSFrodo.Reprogram.mass_formula,ok]

theorem output_congr (ok : Hybrid.win (m.output T .once) = Hybrid.win (n.output T .once))
    (mode : Public.Mode) : m.output T mode = n.output T mode := by
  cases mode <;> simp only [Shared.Monitor.output,trial_congr ok]
end

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical QuantumDecapInstrument.Sequence
open Coherent (source_fits inner_within)
open Coherent.Synth (norm_input)
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (b : Engine a sz)
    (j : ℕ) (z : Packet p (users j) (caps j)) (h : Tape p) (T : Table p)
local notation "cap" => caps j
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "R" => Routed.Joint.programs a j cap z h T
local notation "Z" => Physical.emptyEntry p W
local notation "E" => Detector.layout a sz j z h T
local notation "d" => placeWidth a sz j
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "raw" => AddressWire.Budget.output (printers a sz b) j z

def parsed (f : AddressWire.Mode p d) :=
  (AddressWire.decoded (w:=d) f raw).compile (Q+Q)
def ideal (table : Tape p) := (parsed a sz b j z AddressWire.run).atTape table
def actual {t : ℕ} (coin : Coins p t) :=
  (parsed a sz b j z (AddressWire.seeded coin)).atTape (PrivateCoins.eval coin)

variable (base : Ietf.Primitives)
local notation "ctl" => Control.compile (Routed.Joint.Run.tree R) (source_fits a j cap z h T base) v₀ (norm_input p W) Z
theorem measured {f : AddressWire.Mode p d}
    (ok : BasisParts E h T z.1.candidate (ctl).plan (AddressWire.decoded (w:=d) f raw)) :
    Hybrid.win (((parsed a sz b j z f).atTape h).output T .once) =
      Hybrid.win (Public.readout (ctl).plan z.1.candidate .once) := by
  apply ok.correct.correct _ (ctl).length le_rfl
  unfold Control.compile
  exact SparseDB.script_safe _ _ _ _ (SparseDB.build_good _ _ _ (BitSparse.valid a j cap z h T))
    (SparseDB.blank_within _ (inner_within p W) _)

variable {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
include base in
theorem agreement (l : TickColumns a sz b j z ht T AddressWire.run)
    (r : TickColumns a sz b j z ht T (AddressWire.seeded coin)) :
    Hybrid.win ((actual a sz b j z coin).output T .once) =
    Hybrid.win ((Machine.ideal a sz b j z ht).output T .once) :=
  (measured a sz b j z ht T base (f:=AddressWire.seeded coin)
    (seeded_basis a sz b j z T coin base r)).trans
  (measured a sz b j z ht T base (f:=AddressWire.run)
    (generated_basis a sz b j z ht T base l)).symm

include base in
theorem ExecutesBody.agrees (k : ExecutesBody a sz b) :
    Hybrid.win ((actual a sz b j z coin).output T .once) =
    Hybrid.win ((Machine.ideal a sz b j z ht).output T .once) :=
  agreement a sz b j z T base coin (k.correct a sz b j z ht T)
    (columns_of_body a sz b j z _ T (physical coin T d)
      (fun regs inv => Select.seeded a sz j z regs T coin inv) (k.seeded j z coin T))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
