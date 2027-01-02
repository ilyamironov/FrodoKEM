import SynthLayout
import SynthFieldEndpoint
import SynthHashPiece
import SynthFieldPiece
import SynthSwitch
import CoherentBody
import CoherentGuardWidePrice
import CoherentPins
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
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

open Wide.Common.Direct
open Shared.Circuit.Predicate (bundle)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)

def expands {w : ℕ} : Pulse.Output p w u → Bool
  | some (.expand,_) => true
  | _ => false

def reads {w : ℕ} : Pulse.Output p w u → Bool
  | some (.lanePost,_) => true
  | _ => false

def skip {w : ℕ} : Pulse.Output p w u → Pulse.Output p w u
  | some (.select ..,_) => none
  | o => o

/-- A closed value used only in operations whose semantics do not
depend on the expansion table. No row of the actual table is captured. -/
def dummy (p : Profile) : Table p := fun _ _ => Vector.replicate _ 0x50

def finish : Pulse.Output p w u → Unitary J
  | some (.expand,_) | some (.select ..,_) => LinearIsometryEquiv.refl ℂ _
  | some (.lanePost,_) => hashGate w q k l coin true
  | some (.digest,_) => hashGate w q k l coin false
  | some (.restore r,_) =>
    ((SynthField.endpointPlan p w q k hk r).circuit l).run (dummy p)
  | some (.response i ct a,_) =>
    let r := SynthField.endpoint z coin i ct a
    ((SynthField.endpointPlan p w q k hk r).circuit l).run (dummy p)
  | some (.saveReply,j) =>
    ((SynthField.savePlan p w q k hk le j).circuit l).run (dummy p)
  | some (.gate g,_) => (direct cx w q k l le coin (dummy p) ok (gateStep d g)).run
  | some (.observe i,j) => (direct cx w q k l le coin (dummy p) ok (observeStep d j i)).run
  | _ => LinearIsometryEquiv.refl ℂ _

def choose (b : Bool) (U : Unitary J) : Unitary J :=
  if b then U else LinearIsometryEquiv.refl ℂ _

def front (o : Pulse.Output p w u) : Unitary J :=
  ((choose w q k l (expands o) ((execute w q k l le coin (expandStep p w d)).run T)).trans
    (choose w q k l (reads o) ((execute w q k l le coin (request w)).run T))).trans
      (finish cx w q k l le coin z ok hk o)

theorem front_ok (o : Pulse.Output p w u) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ B) (y : Label p w d) (hy : Physical.cost p w d y ≤ B) :
    front cx w q k l le coin T z ok hk o
      (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) 1) ((E).label y) =
        output V T G b₀ d (skip o) (EuclideanSpace.single x 1) y := by
  have idle : @EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) (1 : ℂ) ((E).label y) =
      EuclideanSpace.single x (1 : ℂ) y := by
    have good := (plus cx w q k l le).faithful
    have iff : (E).label y = (E).label x ↔ y = x :=
      ⟨good y x hy hx,congrArg _⟩
    simp [iff]
  have localOp (s : Step p w d) := (direct cx w q k l le coin (dummy p) ok s).ok x hx y hy
  rcases o with _|⟨op,j⟩
  · exact idle
  cases op with
  | gate g =>
    have good := localOp (gateStep d g)
    exact good.trans (congrArg (fun U : Unitary (Label p w d) => U (EuclideanSpace.single x 1) y)
      (gateStep_eq V (dummy p) G b₀ H d j g))
  | expand =>
    simp only [skip,output]
    rw [← expandStep_eq V T G b₀ H w d j]
    exact (direct cx w q k l le coin T ok (expandStep p w d)).ok x hx y hy
  | observe i =>
    have good := localOp (observeStep d j i)
    exact good.trans (congrArg (fun U : Unitary (Label p w d) => U (EuclideanSpace.single x 1) y)
      (observeStep_eq V (dummy p) G b₀ H d j i))
  | launch =>
    simp only [skip,output]
    rw [← launch_eq V T G b₀ H w d j]
    exact idle
  | lanePre =>
    simp only [skip,output]
    rw [← lanePre_eq V T G b₀ H w d j]
    exact idle
  | requestPre =>
    simp only [skip,output]
    rw [← requestPre_eq V T G b₀ H w d j]
    exact idle
  | lanePost =>
    simp only [skip,output]
    rw [lanePost_eq z H T w d j]
    have good := (after cx le (direct cx w q k l le coin T ok (request w))
      (lastHash V w d)).ok x hx y hy
    let ψ := (execute w q k l le coin (request w)).run T (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) 1)
    change hashGate w q k l coin true ψ ((E).label y) = _
    exact (final_label cx w q k l le coin T z ψ y).trans
      (((lastHash V w d).at_label (plus cx w q k l le) ψ y hy).symm.trans good)
  | digest =>
    let m := digest V T G b₀ w d j
    let ψ := @EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) (1 : ℂ)
    exact (digest_label cx w q k l le coin T z j ψ y).trans
      ((m.at_label (plus cx w q k l le) ψ y hy).symm.trans (m.single (plus cx w q k l le) x hx y hy))
  | select i ct => exact idle
  | response i ct a =>
    exact (SynthField.responseEndpointPiece cx w q k l le hk (dummy p)
      V G i ct a j _ (SynthField.endpoint_eq z coin i ct a T)).ok x hx y hy
  | saveReply => exact (SynthField.savePiece cx w q k l le hk (dummy p) V G j).ok x hx y hy
  | restore r => exact (SynthField.restorePiece cx w q k l le hk (dummy p) V G r j).ok x hx y hy

def route (test : Pulse.Output p w u → Bool) (s : Step p w d) :
    Shared.Circuit p (Stack p w u q k l) :=
  Shared.Circuit.Predicate.control (fun v : F => test (Pulse.Payload.decode (4*q) v))
    (rowBits p) (execute w q k l le coin s) (width_fit w q k l le coin s)

def runFront : Shared.Circuit p (Stack p w u q k l) :=
  .seq (.seq (route w q k l le coin expands (expandStep p w d))
    (route w q k l le coin reads (request w)))
    (.fixed (bundle (rowBits p) fun v : F =>
      finish cx w q k l le coin z ok hk (Pulse.Payload.decode (4*q) v)))

theorem runFront_eq :
    (runFront cx w q k l le coin z ok hk).run T =
      bundle (rowBits p) (fun v : F =>
        front cx w q k l le coin T z ok hk (Pulse.Payload.decode (4*q) v)) := by
  simp only [runFront,route,Shared.Circuit.run,Shared.Circuit.Predicate.control_run,
    Shared.Circuit.Predicate.switched,Shared.Circuit.Predicate.bundle_trans]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
