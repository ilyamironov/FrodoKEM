import SynthTests
import SynthPass
import CoherentPublic
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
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
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "D" => Val (addressWidth p) → Bool
local notation "emb" => place (p:=p) (u:=U) W Q k ℓ
local notation "mp" => place_inj (p:=p) (u:=U) W Q k ℓ

def hold (p : Profile) (w u q k l : ℕ) (V : Unitary (Coherent.Space p w q k l)) :
    Unitary (Hardware p w u q k l) :=
  act fun _ => act fun _ => act fun _ => act fun _ => V

theorem hold_along (V : Unitary J) :
    Physical.HeaderGate.Along emb (passive F₀ V) (hold p W U Q k ℓ V) := by
  intro s t right x
  change V (WithLp.toLp 2 (fun i => t (emb (x.1,i)))) x.2 =
    V (WithLp.toLp 2 (fun i => s (x.1,i))) x.2
  apply congrArg (fun ψ => V ψ x.2)
  ext i
  exact right _

def initCircuit (p : Profile) (w u q k l : ℕ) : Shared.Circuit p (Hardware p w u q k l) :=
  .fixed (hold p w u q k l (Wide.Common.boot p
    (BitSparse.width p w q (reserveSize p w q k)+1) l (fun _ => Stage.blank p) (dummy p)))

def mark (p : Profile) (w u c q k : ℕ) :=
  Finset.univ.filter fun y : Hardware p w u q k (WideRead.Board.reserve p w u c q) =>
    (y.2.2.1,y.2.2.2.2) ∈ marks (Pins.Code p w u q) p w u c q k

def inspect (idx : Option ℕ) : Shared.Circuit p P :=
  .fixed (hold p W U Q k ℓ (WideRead.Board.concrete W U cap Q (reserveSize p W Q k)
    z idx ops (dummy p) (Source.Adaptive.Readout.output_le a j z.1.keys) coin))

def score (mode : Public.Mode) : ℝ :=
  monitor (Q+Q) (fun A => (blockFor cx ok a j cap z coin k ℓ hk A).run T)
    (fun idx => (inspect a j cap z coin k idx).run T) (mark p W U cap Q k)
    (prepared ((initCircuit p W U Q k ℓ).run T) (emb (blank F₀ p W Q k ℓ))) mode

theorem agrees (base : Ietf.Primitives) (mode : Public.Mode) :
    score cx ok a j cap z coin T k hk mode =
      Control.Structural.score z.1.candidate (R).tree (R).height (Q+Q) (4*Q)
        (Branch.put (Stage.blank p) (emptyInit (EuclideanSpace.single (Source.blank p W false) 1)))
        mode Z := by
  refine monitor_eq (SparseDB.right SparseDB.weight) z.1.candidate (R).tree Z
    (source_fits a j cap z h₀ T base) (source_within a j cap z h₀ T)
    (BitSparse.valid a j cap z h₀ T) _ (inner_within p W)
    (Extend.lift mp (register cx a j cap z coin T k ℓ))
    (fun A => (blockFor cx ok a j cap z coin k ℓ hk A).run T)
    (fun idx => (inspect a j cap z coin k idx).run T) (mark p W U cap Q k)
    _ ?_ (fun A ha => sweep cx ok a j cap z coin T k ℓ hk A ha) ?_ mode
  · exact Extend.start mp _ (hold_along a j cap k _) _ _
      (start F₀ cx W Q k ℓ (R).fits (fun _ => Stage.blank p) (dummy p))
  · intro idx
    unfold inspect
    rw [WideRead.Board.concrete_independent _ _ _ _ _ _ _ _ (dummy p) T]
    apply BasisTest.correct
    exact Extend.test mp _ (hold_along a j cap k _) _ _ _
      (fun x => by simp [mark,place,cleared]) (detector F₀ cx a j cap z coin T k idx base)

theorem public_score (base : Ietf.Primitives) (data : Wire.PublicData p U cap) (mode : Public.Mode) :
    score cx ok a j cap (data,MatrixOracle.registered (ofBase p base) data.keys) coin T k hk mode =
    Hybrid.win (publicTest base (a.strategy j) cap Q Q Q (a.fit j)
      (publicView coin T data) data.salt (auxiliary coin data) data.body data.candidate mode) := by
  refine (agrees cx ok a j cap _ coin T k hk base mode).trans ?_
  exact (Coherent.agrees cx ok a j cap _ coin T k base mode).symm.trans
    (public_eq cx ok a j cap coin T k base data mode)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
