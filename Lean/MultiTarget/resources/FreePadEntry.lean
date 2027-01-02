import FreePadSpec
import PulsePad
import CoherentSource

/-! Fixing the selector depth at the public clock bound. The simulated
state remains at the actual tree height. Padding changes neither sparse
occupancy nor physical label, so the comparison is made directly on
each live column and does not assert equality on unused registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 810000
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
private def padPoint {F J : Type} [Fintype F] [Fintype J] (x : Word F × J) :
    State (Word F × J) := EuclideanSpace.single x 1

private theorem padPlaced {I F J : Type} [Fintype I] [Fintype F] [Fintype J]
    (e : Word F × J → I) (h : Function.Injective e) (x v : Word F × J) :
    @EuclideanSpace.single I ℂ _ (Classical.typeDecidableEq _) (e x) 1 (e v) =
      padPoint x v := by
  simp [padPoint,h.eq_iff]

theorem padUnique {I Y : Type} (e : Y) {n H : ℕ} (le : n ≤ H) :
    Function.Injective (Stage.pad (I:=I) e n H) := by
  induction n generalizing H with
  | zero =>
    intro x y eq
    have h := congrArg (Control.visible I Y H) eq
    rw [Stage.pad_visible _ _ le,Stage.pad_visible _ _ le] at h
    exact h
  | succ n ih =>
    cases H with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ H =>
      intro x y eq
      change (x.1,Stage.pad e n H x.2) = (y.1,Stage.pad e n H y.2) at eq
      have h₁ := congrArg Prod.fst eq
      exact Prod.ext h₁
        (ih (Nat.le_of_succ_le_succ le) (congrArg Prod.snd eq))

theorem padCost {H : ℕ} (le : n ≤ H) (x : Label p w n) :
    Physical.cost p w H (Stage.pad (emptyEntry p w) n H x) = Physical.cost p w n x := by
  simp only [Physical.cost,SparseDB.recordWeight,Function.comp_apply,Stage.pad_visible _ _ le]

theorem padLayout (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ)
    (le : n ≤ 2*q) (x : Label p w n) :
    (Wide.Common.layout cx w q k l le_rfl).label (Stage.pad (emptyEntry p w) n (2*q) x) =
      (Wide.Common.layout cx w q k l le).label x := by
  have recs (a : Entry p w) : records a (2*q) (Stage.pad a n (2*q) x) = records a (2*q) x := by
    funext i
    simp only [Physical.records,Stage.pad_history a x le]
  simp only [Wide.Common.layout,Extend.lift,Function.comp_apply,BitSparse.frame,
    Physical.layout,Physical.label,Stage.pad_visible _ x le,recs]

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

local notation "loc" => Wide.Common.layout cx W Q S l
local notation "point" => (fun x : Jᵣ => place (p:=p) (u:=U) W Q k l (clean F₀ x))

theorem depthCell (le : d ≤ 2*Q) (A : Pass) (i : ℕ) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W d) (hx : Physical.cost p W d x ≤ bound+1)
    (y : Label p W d) (hy : Physical.cost p W d y ≤ bound+1) :
    (indexed cx ok a j cap z coin k l hk le A i).run T
      (@EuclideanSpace.single P ℂ _ (Classical.typeDecidableEq _) (point ((loc le).label x)) 1)
      (point ((loc le).label y)) =
      (tick (R).tree d A i).eval Z (EuclideanSpace.single x 1) y := by
  let f := Pins.instruction W Q k l le z ops A i
  have selectEq := selected (J:=Jᵣ) (d:=d) a j cap z h₀ T A i hi (loc le).label f
    (Pins.reads cx W Q k l le T z ops A i h₀ ha hi)
    (ideal cx W Q k l le coin T z ok hk) x y
    (fun o => ideal_ok cx W Q k l le coin T z ok hk o x hx y hy)
  let x₀ : Fᵣ × Jᵣ := clean _ ((loc le).label x)
  let emb : Fᵣ × Jᵣ → P := place W Q k l
  have inj : Function.Injective emb := place_inj W Q k l
  have actual := circuit_at cx W Q k l le coin T z ok hk f
    (padPoint (F:=F₀) (J:=Jᵣ) x₀)
    (@EuclideanSpace.single P ℂ _ (Classical.typeDecidableEq _) (emb x₀) 1)
    (padPlaced (F:=F₀) (J:=Jᵣ) emb inj x₀) y hy
  have combined := actual.trans selectEq
  exact combined

local notation "step" => paddedIssue cx ok a j cap z coin k l hk

theorem paddedCell (A : Pass) (i : ℕ) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height) (hx : Physical.cost p W (R).height x ≤ bound+1)
    (y : Label p W (R).height) (hy : Physical.cost p W (R).height y ≤ bound+1) :
    (step A i).run T ((E).pack (EuclideanSpace.single x 1)) ((E).label y) =
      (tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1) y := by
  let pad := Stage.pad (I:=Physical.Base p W) Z (R).height (2*Q)
  have h := depthCell cx ok a j cap z coin T k l hk le_rfl A i ha hi
    (pad x) ((padCost (R).fits x).trans_le hx) (pad y) ((padCost (R).fits y).trans_le hy)
  have fit := Coherent.source_fits a j cap z h₀ T Ietf.fipsPrimitives
  have injective : Function.Injective pad := padUnique Z (R).fits
  have along := Routed.Joint.Switch.pad_tick Z (R).tree fit (R).fits A i
  have link := along (EuclideanSpace.single x 1) (EuclideanSpace.single (pad x) 1)
    (fun r => by change EuclideanSpace.single (pad x) (1 : ℂ) (pad r) = _
                 simp [injective.eq_iff]) y
  dsimp only [pad] at h
  rw [padLayout cx W Q S l (R).fits x,padLayout cx W Q S l (R).fits y] at h
  rw [(E).single]
  exact h.trans link

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
