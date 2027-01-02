import FreePadTick
import SynthBasis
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

local notation "E" => Extend.lift mp (Coherent.register cx a j cap z coin T k ℓ)
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))
local notation "steps" => paddedBlock cx ok a j cap z coin k ℓ hk
local notation "det" => inspect a j cap z coin k
local notation "F" => mark p W U cap Q k
local notation "prog" => paddedScript cx ok a j cap z coin k hk


open private sweep_of_columns from SynthPass
open private basis_of_run from SynthBasis
local notation "bound" => 2*(Q+Q)
local notation "step" => paddedIssue cx ok a j cap z coin k ℓ hk

theorem paddedSweep (A : Pass) (ha : Routed.Ready (Q+Q) A)
    (v : State (Label p W (R).height)) (hv : SparseDB.Within (Physical.cost p W (R).height) bound v) :
    (paddedBlock cx ok a j cap z coin k ℓ hk A).run T ((E).pack v) =
      (E).pack (Control.Structural.play Z (R).tree (R).height A (4*Q) v) := by
  rw [paddedBlock,series_run]
  have col := fun i => paddedColumn cx ok a j cap z coin T k ℓ hk A i ha
  with_reducible_and_instances
    exact sweep_of_columns cx a j cap z coin T k ℓ A (fun i => (step A i).run T) col v hv

theorem paddedPass (A : Pass) (ha : Routed.Ready (Q+Q) A) :
    BasisGate E (Control.Structural.play Z (R).tree (R).height A (4*Q)) ((steps A).run T) :=
  basis_of_run _ _ _ (paddedSweep cx ok a j cap z coin T k hk A ha)

theorem paddedStartup (h : Tape p) :
    prepared (gate h T (prog).boot) (prog).initial =
    (E).pack (Control.Structural.play Z (R).tree (R).height .boot (4*Q)
      (Control.blank Z v₀ (R).height)) := by
  have first : prepared ((initCircuit p W U Q k ℓ).run T) (emb (blank F₀ p W Q k ℓ)) =
      (E).pack (Control.blank Z v₀ (R).height) :=
    Extend.start mp _ (hold_along a j cap k _) _ _
      (start F₀ cx W Q k ℓ (R).fits (fun _ => Stage.blank p) (dummy p))
  exact (congrArg ((steps .boot).run T) first).trans
    (paddedSweep cx ok a j cap z coin T k hk .boot (Or.inl rfl) _
      (live_mono (SparseDB.blank_within Z (inner_within p W) (R).height) (Nat.zero_le _)))

theorem paddedBasis (base : Ietf.Primitives) (h : Tape p) :
    BasisParts E h T z.1.candidate
      (Control.compile (R).tree (source_fits a j cap z h₀ T base) v₀ (norm_input p W) Z).plan prog := by
  exact plan_parts z.1.candidate (R).tree (source_fits a j cap z h₀ T base)
    (source_within a j cap z h₀ T) v₀ (norm_input p W) Z E h T prog
    (paddedCells cx ok a j cap z coin k hk) rfl (paddedStartup cx ok a j cap z coin T k hk h)
    (fun i => paddedPass cx ok a j cap z coin T k hk _ (.inr ⟨i,.inl rfl⟩))
    (fun i => paddedPass cx ok a j cap z coin T k hk _ (.inr ⟨i,.inr rfl⟩))
    (fun i => test_basis cx a j cap z coin T k base (some i.val))
    (test_basis cx a j cap z coin T k base none)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
