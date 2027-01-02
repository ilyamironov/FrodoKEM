import CoherentMux
import CoherentReplayNet
import CoherentPayloadDecode

/-! Connect the controller to the saved records in the common sparse
layout. No table or source state is consulted to select a branch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1

open MatrixOracle.Fetch
open WideRead (span)
open WideRead.Board (reserve)
open Source.Adaptive
namespace Pins

def atSlot (p : Profile) (w q : ℕ) (le : d ≤ 2*q) (a : Packed.HistoryPin p w d) :
    Packed.HistoryPin p w (2*q) :=
  finProdFinEquiv (Fin.castLE le (finProdFinEquiv.symm a).1,(finProdFinEquiv.symm a).2)

theorem atSlot_ok (x : Label p w d) (j : Packed.HistoryPin p w d) :
    Physical.records (emptyEntry p w) (2*q) x (atSlot p w q le j) =
      Physical.records (emptyEntry p w) d x j := by
  simp only [atSlot,Physical.records,Equiv.symm_apply_apply]
  rfl

abbrev Bus (p : Profile) (w q k l : ℕ) := Wide.Common.Space p (span p w q (reserveSize p w q k)) l

def signals (x : Bus p w q k l) : Packed.HistoryPin p w d → Bool :=
  let src := ((Fetch.view p (portWidth p + span p w q S) (portWidth p + 2)).symm x.2).1
  fun j => (Sum.elim src (fun _ => false))
    (WideRead.history p w q S (u:=0) (atSlot p w q le j))

theorem signals_ok (x : Label p w d) :
    signals w q k l le ((E).label x) = Physical.records (emptyEntry p w) d x := by
  funext i
  let root := (BitSparse.frame cx w q S le).label x
  change signals w q k l le (Wide.Common.embed l root) i = _
  simp only [signals,Wide.Common.embed,Wide.binary_store,Equiv.symm_apply_apply]
  rw [← atSlot_ok w q le x i]
  simp only [WideRead.history,WideRead.wire,Sum.elim_inl,UniformGate.binary]
  erw [Physical.Suffix.high]
  simp only [root,BitSparse.frame,Physical.layout,Physical.label,Physical.extras]
  erw [Physical.Suffix.high,Physical.Suffix.low,Physical.Suffix.high,Physical.Suffix.high,
    Physical.Suffix.high,Physical.Suffix.low]

variable [NeZero u] (z : Packet p u c) (ops : List (Source.Opcode p)) (A : Pass) (i : ℕ)
abbrev Code (p : Profile) (w u q : ℕ) := Pulse.Payload.Pin p w u (4*q)
def instruction (x : Bus p w q k l) : Word (Code p w u q) :=
  (Packed.Tick.network (Packed.rows z) (emptyEntry p w) d (4*q) A i ops).eval
    (signals w q k l le x)

theorem phase (ha : Routed.Ready (q+q) A) : Pulse.index A ≤ 4*q := by
  rcases ha with rfl|⟨a,rfl|rfl⟩ <;> simp only [Pulse.index] <;> omega

theorem reads (h : Tape p) (ha : Routed.Ready (q+q) A) (hi : i < 4*q) (x : Label p w d) :
    instruction w q k l le z ops A i ((E).label x) =
      Pulse.Payload.encode (4*q) (Pulse.run (Stage.context z h T) w ops A i (tags d x)) := by
  rw [instruction,signals_ok,Packed.rows_packet z h T]
  exact Packed.Tick.network_ok _ _ _ _ _ _ _ _ (phase q A ha) hi.le

end Pins

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
