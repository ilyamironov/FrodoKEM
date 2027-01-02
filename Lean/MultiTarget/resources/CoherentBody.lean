import CoherentSpace
import CoherentFields
import CoherentGuardObserve
import CoherentGuardLane

/-! The sparse body for each decoded instruction. The physical command
and read are the earlier direct circuits. Occupancy-preserving operations
use the restricted permutations from CoherentFields. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 480000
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
variable [NeZero u] (z : Packet p u c)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p

def request : Step p w d := ⟨[],true⟩

def applyCode (ok : BitRecord.Select.Aligned cx) (o : Pulse.Output p w u) :
    Piece cx w q k l le (output V T G b₀ d o) := by
  let run := direct cx w q k l le coin T ok
  rcases o with _|⟨op,j⟩
  · unfold output
    rw [← none_eq V T G b₀ H w d]
    exact run (idleStep p w d)
  cases op with
  | gate g =>
    unfold output
    rw [← gateStep_eq V T G b₀ H d j g]
    exact run (gateStep d g)
  | expand =>
    unfold output
    rw [← expandStep_eq V T G b₀ H w d j]
    exact run (expandStep p w d)
  | observe i =>
    unfold output
    rw [← observeStep_eq V T G b₀ H d j i]
    exact run (observeStep d j i)
  | launch =>
    unfold output
    rw [← launch_eq V T G b₀ H w d j]
    exact run (idleStep p w d)
  | lanePre =>
    unfold output
    rw [← lanePre_eq V T G b₀ H w d j]
    exact run (idleStep p w d)
  | requestPre =>
    unfold output
    rw [← requestPre_eq V T G b₀ H w d j]
    exact run (idleStep p w d)
  | lanePost =>
    unfold output
    rw [lanePost_eq z H T w d j]
    exact after cx le (run (request w)) (lastHash V w d)
  | digest => exact permute cx le (digest V T G b₀ w d j)
  | select i ct => exact permute cx le (select V T G b₀ w d i ct j)
  | response i ct x => exact permute cx le (reply V T G b₀ w d i ct x j)
  | saveReply => exact permute cx le (storeReply V T G b₀ w d j)
  | restore r => exact permute cx le (restore V T G b₀ w d r j)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
