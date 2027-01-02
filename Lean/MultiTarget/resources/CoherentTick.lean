import CoherentSelected
import CoherentBody

/-! The compiled tick has one coherent instruction word and an inverse.
Its row equations apply up to one occupied slot above the pass boundary.
Live inputs then have no amplitude outside the clean output subspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 430000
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

theorem clean_single {F J : Type} [Fintype F] [Fintype J] (x : Word F × J) :
    @EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) x 1 =
      EuclideanSpace.single x 1 := by
  exact congrArg (fun d => @EuclideanSpace.single _ ℂ _ d x 1) (Subsingleton.elim _ _)

def register := Extend.lift (clean_inj (F:=F₀)) L

def execute (ok : BitRecord.Select.Aligned cx) (A : Pass) (i : ℕ) :=
  dispatch (Pins.instruction W Q k l (R).fits z ops A i)
    (fun v => (applyCode cx W Q k l (R).fits coin T z ok (Pulse.Payload.decode (4*Q) v)).run)

local notation "E" => register cx a j cap z coin T k l
local notation "step" => execute cx a j cap z coin T k l ok

theorem extended : Physical.Extended E := by
  intro x y hx hy eq
  apply (BitSparse.enlarged cx W Q S (R).fits).faithful x y hx hy
  exact Wide.Common.unique l (clean_inj eq)

variable (A : Pass) (i : ℕ)
theorem scalar (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height) (hx : Physical.cost p W (R).height x ≤ bound+1)
    (y : Label p W (R).height) (hy : Physical.cost p W (R).height y ≤ bound+1) :
    (step A i) ((E).pack (EuclideanSpace.single x 1)) ((E).label y) =
      (tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1) y := by
  have eq := selected (J:=Space p W Q k l) (d:=(R).height) a j cap z h₀ T A i hi (L).label
    (Pins.instruction W Q k l (R).fits z ops A i)
    (Pins.reads cx W Q k l (R).fits T z ops A i h₀ ha hi)
    (fun o => (applyCode cx W Q k l (R).fits coin T z ok o).run) x y
    (fun o => (applyCode cx W Q k l (R).fits coin T z ok o).ok x hx y hy)
  rw [(E).single]
  exact (congrArg (fun v => step A i v ((E).label y))
    (clean_single (F:=F₀) (J:=Space p W Q k l) ((E).label x))).trans eq

theorem column (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height)
    (hx : live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x) :
    (step A i) ((E).pack (EuclideanSpace.single x 1)) =
      (E).pack ((tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1)) :=
  BitSparse.local_column E (extended cx a j cap z coin T k l) (R).tree Z A i
    (BitSparse.valid a j cap z h₀ T) x hx (step A i)
    (scalar cx ok a j cap z coin T k l A i ha hi x (BitSparse.occupancy _ _ _ hx))

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
