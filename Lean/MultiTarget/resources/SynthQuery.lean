import SynthBody
import SynthTests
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
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx)
    (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "K" => Stack p w u q k l
local notation "P" => Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)

open StructPort WidePort WidePort.Sparse
open BitSparse BitSparse.Packed Wide.Common.Direct

/-- Only private hashes occur in the held-slot operation. -/
theorem private_only (p : Profile) (w q k : ℕ) :
    (block (Held.middle p w q k)).weighted 0 1 0 = 0 := by
  have word {r : ℕ} (b : ℕ) (g : Fin b → Local (Header p) r) (is : List (Fin b)) :
      (block (is.map fun i => Op.localGate (g i))).weighted 0 1 0 = 0 := by
    rw [← Function.comp_def,← List.map_map]
    exact WideRead.Board.local_no_shared _
  unfold Held.middle BitSparse.Packed.core StructPort.Measured.ops
  erw [Placement.weighted_lift]
  simp only [Route.query,Cell.read,Cell.lookup,Route.updateOps,Route.prekey,
    Cell.gates,Cell.controlledXor,Cell.bitOps]
  repeat first | erw [StructPort.hash_cost] | erw [Placement.cat_calls]
  repeat erw [WideRead.Board.local_no_shared]
  erw [word]
  rfl

theorem compiled_queries {r : ℕ} (xs : List (Op p r)) :
    (Full.compile coin xs).queries = (block xs).weighted 0 1 0 := by
  have one (g : Op p r) : (Full.lower coin g).queries = g.lower.weighted 0 1 0 := by
    cases g with
    | localGate g =>
      exact (SynthField.Plan.local_lower (Wide.one g) (Wide.one_local _) H H).2
    | _ => rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Full.lower coin x).queries + (Full.compile coin xs).queries = _
    rw [one,ih]
    rfl

theorem calls (s : Step p w d) :
    (Wide.Common.Direct.execute w q k l le coin s).queries = (s.commands.map Placement.expansions).sum := by
  rw [Wide.Common.Direct.execute,Shared.Circuit.reserve_queries]
  unfold Turn.plan
  dsimp only
  split
  · change (Full.compile coin (commands q (room p w q k) le s.commands)).queries +
      (0+((Full.compile coin (Held.middle p w q k)).queries+0)) = _
    rw [compiled_queries,compiled_queries,private_only,BitSparse.calls]
    simp
  · rw [compiled_queries,BitSparse.calls,Nat.mul_one]

theorem route_queries (test : Pulse.Output p w u → Bool) (s : Step p w d) :
    (route w q k l le coin test s).queries = 2*(s.commands.map Placement.expansions).sum := by
  rw [route,Shared.Circuit.Predicate.control_queries,calls]

theorem front_queries : (runFront cx w q k l le coin z ok hk).queries = 2 := by
  change (route (u:=u) w q k l le coin expands (expandStep p w d)).queries +
    (route (u:=u) w q k l le coin reads (request w)).queries + 0 = _
  rw [route_queries,route_queries]
  rfl

theorem scan_queries : (scan cx w q k l le coin z hk).queries = 4*(2*(q+q)+2) := by
  change (probe cx w q k l coin z).queries + (0 + (probe cx w q k l coin z).queries) = _
  unfold probe Shared.Circuit.queries
  rw [SynthScan.probe_charge]
  ring

theorem body_queries : (body cx w q k l le coin z ok hk).queries = 16*q + 10 := by
  let C := runFront cx w q k l le coin z ok hk
  change ((C.reserve (Val (addressWidth p) → Bool)).reserve (SynthScan.Scratch p M)).queries +
    (scan cx w q k l le coin z hk).queries = _
  unfold C
  rw [Shared.Circuit.reserve_queries,Shared.Circuit.reserve_queries,front_queries,scan_queries]
  omega

theorem circuit_queries (f : J → F) :
    (circuit cx w q k l le coin z ok hk f).queries = 16*q+10 := by
  change 0 + ((body cx w q k l le coin z ok hk).queries + 0) = _
  rw [body_queries,Nat.add_zero,Nat.zero_add]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
