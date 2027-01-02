import SynthTick
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1350000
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

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "E" => Extend.lift (place_inj (p:=p) (u:=U) W Q k l)
  (Coherent.register cx a j cap z coin T k l)
local notation "step" => issue cx ok a j cap z coin k l hk

variable {X : Type} [Fintype X]

def series (f : ℕ → Shared.Circuit p X) : ℕ → Shared.Circuit p X
  | 0 => .fixed (LinearIsometryEquiv.refl ℂ _)
  | r+1 => .seq (f 0) (series (fun i => f (i+1)) r)

theorem series_run (f : ℕ → Shared.Circuit p X) (r : ℕ) :
    (series f r).run T = chain (fun i => (f i).run T) r := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [series,Shared.Circuit.run,ih,chain]

def blockFor (A : Pass) := series (step A) (4*Q)

private theorem sweep_of_columns (A : Pass)
    (U' : ℕ → Unitary (Hardware p W U Q k l))
    (col : ∀ i, i < 4*Q → ∀ (x : Label p W (R).height),
      live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x →
      U' i ((E).pack (EuclideanSpace.single x 1)) =
        (E).pack ((tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1)))
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    chain U' (4*Q) ((E).pack v) =
      (E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  refine passes E (fun i => (tick (R).tree (R).height A i).eval Z)
    U'
    (live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A) (4*Q) ?_ v ?_
  · intro i hi x hx
    refine ⟨col i hi x hx,?_⟩
    exact tick_live _ Z _ _ _ A i (BitSparse.valid a j cap z h₀ T) x hx
  · intro x hx
    rw [live]
    exact Nat.le_of_not_gt (fun h => hx (hv x h))

theorem sweep (A : Pass) (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    (blockFor cx ok a j cap z coin k l hk A).run T ((E).pack v) =
      (E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  rw [blockFor,series_run]
  exact sweep_of_columns cx a j cap z coin T k l A (fun i => (step A i).run T)
    (fun i => column cx ok a j cap z coin T k l hk A i ha) v hv

theorem uncompute (A : Pass) (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    (blockFor cx ok a j cap z coin k l hk A).inverse.run T
      ((E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v)) = (E).pack v := by
  rw [Shared.Circuit.run,← sweep cx ok a j cap z coin T k l hk A ha v hv,
    LinearIsometryEquiv.symm_apply_apply]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
