import FreePadEntry
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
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
open BitSparse.Packed (reserveSize)
open private column_of_entries from SynthTick
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k l : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "S" => reserveSize p W Q k
local notation "L" => Wide.Common.layout cx W Q S l (Routed.Joint.Run.fits R)
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "bound" => 2*(Q+Q)

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "Jᵣ" => Coherent.Space p W Q k l
local notation "P" => Hardware p W U Q k l
local notation "Fᵣ" => Word F₀
local notation "E" => Extend.lift (place_inj (p:=p) (u:=U) W Q k l)
  (Coherent.register cx a j cap z coin T k l)
local notation "step" => paddedIssue cx ok a j cap z coin k l hk

theorem paddedColumn (A : Pass) (i : ℕ) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height)
    (hx : live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x) :
    (step A i).run T ((E).pack (EuclideanSpace.single x 1)) =
      (E).pack ((tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1)) :=
  by
    refine column_of_entries cx a j cap z coin T k l A i x hx ((step A i).run T) ?_
    exact fun y hy => paddedCell cx ok a j cap z coin T k l hk A i ha hi x
      (BitSparse.occupancy (R).tree A i hx) y hy

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
