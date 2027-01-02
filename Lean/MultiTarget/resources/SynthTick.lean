import SynthBody
import SynthHeight
import CoherentPass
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
private def sourcePoint {F J : Type} [Fintype F] [Fintype J] (x : Word F × J) :
    State (Word F × J) := EuclideanSpace.single x 1

private theorem placed {I F J : Type} [Fintype I] [Fintype F] [Fintype J]
    (e : Word F × J → I) (h : Function.Injective e) (x v : Word F × J) :
    @EuclideanSpace.single I ℂ _ (Classical.typeDecidableEq _) (e x) 1 (e v) =
      sourcePoint x v := by
  simp [sourcePoint,h.eq_iff]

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

def indexed {d : ℕ} (le : d ≤ 2*Q) (A : Pass) (i : ℕ) : Shared.Circuit p P :=
  circuit cx W Q k l le coin z ok hk (Pins.instruction W Q k l le z ops A i)

/-- The choice of register depth is common to all hidden inputs. -/
def issue (A : Pass) (i : ℕ) : Shared.Circuit p P :=
  indexed cx ok a j cap z coin k l hk
    (Routed.Joint.programs a j cap z (fun _ => Stage.blank p) (dummy p)).fits A i

theorem issue_eq (A : Pass) (i : ℕ) :
    issue cx ok a j cap z coin k l hk A i =
      indexed cx ok a j cap z coin k l hk (R).fits A i := by
  have he : (Routed.Joint.programs a j cap z (fun _ => Stage.blank p) (dummy p)).height =
      (R).height := Source.Adaptive.height_public a j cap z _ _ _ _
  have same {d d' : ℕ} (e : d = d') (a₁ : d ≤ 2*Q) (a₂ : d' ≤ 2*Q) :
      indexed cx ok a j cap z coin k l hk a₁ A i =
        indexed cx ok a j cap z coin k l hk a₂ A i := by
    cases e
    rfl
  exact same he _ _

theorem faithful : Physical.Extended E := by
  intro x y hx hy eq
  apply Coherent.extended cx a j cap z coin T k l x y hx hy
  exact place_inj W Q k l eq

local notation "step" => issue cx ok a j cap z coin k l hk

theorem cell (A : Pass) (i : ℕ) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height) (hx : Physical.cost p W (R).height x ≤ bound+1)
    (y : Label p W (R).height) (hy : Physical.cost p W (R).height y ≤ bound+1) :
    (step A i).run T ((E).pack (EuclideanSpace.single x 1)) ((E).label y) =
      (tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1) y := by
  let f := Pins.instruction W Q k l (R).fits z ops A i
  have selectEq := selected (J:=Jᵣ) (d:=(R).height) a j cap z h₀ T A i hi (L).label f
    (Pins.reads cx W Q k l (R).fits T z ops A i h₀ ha hi)
    (ideal cx W Q k l (R).fits coin T z ok hk) x y
    (fun o => ideal_ok cx W Q k l (R).fits coin T z ok hk o x hx y hy)
  let x₀ : Fᵣ × Jᵣ := clean _ ((L).label x)
  let emb : Fᵣ × Jᵣ → P := place W Q k l
  have inj : Function.Injective emb := place_inj W Q k l
  rw [issue_eq cx ok a j cap z coin T k l hk, indexed, (E).single]
  have actual := circuit_at cx W Q k l (R).fits coin T z ok hk f
    (sourcePoint (F:=F₀) (J:=Jᵣ) x₀)
    (@EuclideanSpace.single P ℂ _ (Classical.typeDecidableEq _) (emb x₀) 1)
    (placed (F:=F₀) (J:=Jᵣ) emb inj x₀) y hy
  have combined := actual.trans selectEq
  exact combined

private theorem column_of_entries (A : Pass) (i : ℕ)
    (x : Label p W (R).height)
    (hx : live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x)
    (V : Unitary P)
    (entries : ∀ (y : Label p W (R).height), Physical.cost p W (R).height y ≤ bound+1 →
      V ((E).pack (EuclideanSpace.single x 1)) ((E).label y) =
        (tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1) y) :
    V ((E).pack (EuclideanSpace.single x 1)) =
      (E).pack ((tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1)) :=
  BitSparse.local_column E (faithful cx a j cap z coin T k l) (R).tree Z A i
    (BitSparse.valid a j cap z h₀ T) x hx V entries

theorem column (A : Pass) (i : ℕ) (ha : Routed.Ready (Q+Q) A) (hi : i < 4*Q)
    (x : Label p W (R).height)
    (hx : live (SparseDB.right SparseDB.weight) (R).tree (R).height bound A i x) :
    (step A i).run T ((E).pack (EuclideanSpace.single x 1)) =
      (E).pack ((tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1)) :=
  column_of_entries cx a j cap z coin T k l A i x hx ((step A i).run T)
    (cell cx ok a j cap z coin T k l hk A i ha hi x (BitSparse.occupancy (R).tree A i hx))

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
