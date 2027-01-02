import AddressVerified
import MonitorBoardBasis
import MonitorPass
import MonitorBoardStartup

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open Physical
open QuantumDecapInstrument.Sequence
open Coherent (source_fits source_within inner_within passes)
open Coherent.Synth (norm_input plan_parts)
open private basis_of_run from SynthBasis
open AddressWire.Factory (Block)
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower

variable {p : Profile}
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
local notation "L" => image a sz b j z
local notation "d" => placeWidth a sz j
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "bound" => 2*(Q+Q)
open GHS5
local notation "driver" => printers a sz b
local notation "raw" => AddressWire.Budget.output driver j z

/-- This builder actually executes the padded public machine. -/
def build (A : MatrixOracle.Oracle p) (data : Wire.PublicData p U cap) :=
  AddressWire.decoded (p:=p) (w:=d) AddressWire.run
    (AddressWire.Budget.output driver j (data,MatrixOracle.registered A data.keys))

theorem generated_basis (base : Ietf.Primitives)
    (ok : TickColumns a sz b j z h T AddressWire.run) :
    BasisParts E h T z.1.candidate
      (Control.compile (R).tree (source_fits a j cap z h T base) v₀ (norm_input p W) Z).plan
      (AddressWire.decoded (w:=d) AddressWire.run raw) := by
  rw [(AddressWire.Budget.packet driver j z).1]
  exact basis a sz b j z h T base (logical h T d) (Detector.startup a sz j z h T)
    ok (fun idx => Detector.basis a sz j z idx h T base)

variable {r : ℕ} (c : Coins p r)
local notation "hc₀" => PrivateCoins.eval c
local notation "joint" => Routed.Joint.programs a j cap z hc₀ T

theorem seeded_basis (base : Ietf.Primitives)
    (ok : TickColumns a sz b j z hc₀ T (AddressWire.seeded c)) :
    BasisParts (Detector.layout a sz j z hc₀ T) hc₀ T z.1.candidate
      (Control.compile (joint).tree (source_fits a j cap z hc₀ T base) v₀ (norm_input p W) Z).plan
      (AddressWire.decoded (w:=d) (AddressWire.seeded c) raw) := by
  have out : raw = AddressWire.Binary.emit (listing a sz b j z) :=
    ((driver).uniform.withClock.1.generates j z).2
  rw [out,AddressWire.decoded_emit]
  exact basis a sz b j z hc₀ T base (physical c T d) (Detector.seeded_startup a sz j z T c)
    ok (fun idx => Detector.seeded_basis a sz j z idx T c base)

/-- Only a live tick column is required. In particular, the private
tape is arbitrary and is never an input to the printing machine. -/
def Correct : Prop := ∀ (z : Packet p U cap) h T,
  TickColumns a sz b j z h T AddressWire.run

theorem columns (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (ok : Correct a sz b j) :
    let g := (splitTape p h).1
    let pk := data.keys
    let task := (a.strategy j T).play pk
    let wit := cfg (u:=U) base cap (Classical.arbitrary _,T,g)
    let enc := fun x => (pke p (primitives p base T)).encrypt (pk (digestOwner p (g ∘ pk) x))
    Columns (g ∘ pk) data.fallback enc TwoMarks.pad
      (Wire.emit g (Parallel.compile task) (Hist.empty (limit:=cap)))
      ((a.strategy j T).initial pk) ((a.strategy j T).unit pk) (parallel_paired g task _)
      (parallel_bound wit task Q Q Q (a.fit j T pk)) data.salt
      ((splitTape p h).2.1,(splitTape p h).2.2,data.pads) data.body
      h T data.candidate (build a sz b j (ofBase p base) data) := by
  intro g pk task wit enc
  let pkt := (data,MatrixOracle.registered (ofBase p base) pk)
  have checked := generated_basis a sz b j pkt h T base (ok pkt h T)
  unfold enc
  rw [← MatrixOracle.reencrypt_eq]
  exact ⟨_,checked⟩

theorem corresponds {Y : Type} (base : Y → Ietf.Primitives) (ok : Correct a sz b j) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz b j) := by
  intro x v salts aux body m
  let data : Wire.PublicData p U cap :=
    ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,salts,aux.2.2,body,m⟩
  let table := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let privateTable := (splitTape p).symm (g,aux.1,aux.2.1)
  have done := columns a sz b j privateTable table (base x) data ok
  dsimp only at done
  unfold privateTable at done
  rw [Equiv.apply_symm_apply] at done
  exact done

theorem zero (zero : Q = 0) : Correct a sz b j := by
  intro pkt ht table mode pos A e ha i hi
  omega

theorem zero_corresponds {Y : Type} (base : Y → Ietf.Primitives) (hq : Q = 0) :
    MatrixOracle.Monitor.Corresponds a base j (build a sz b j) :=
  corresponds a sz b j base (zero a sz b j hq)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
