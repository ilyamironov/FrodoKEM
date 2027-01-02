import SelectLiveCore
import CoherentSelected
import SynthEffect
import FreePadEntry

/-! Stability of a selected instruction and the corresponding exact
source column, first at an arbitrary reader depth and then after unpadding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 430
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical

variable {p : Profile} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (A : Pass) (i : ℕ)
    (user : Fin (users j)) (ct : Source.Cipher p) (idx : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "h₀" => PrivateCoins.eval coin
local notation "V" => Stage.context z h₀ T
local notation "G" => Prod.fst (Wire.splitTape p h₀)
local notation "b₀" => Stage.blank p
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "reader" => Pulse.run V W ops A i
local notation "Z" => Physical.emptyEntry p W
local notation "op₀" => (some (Pulse.Code.select (w:=W) user ct,idx))
local notation "put" => Coherent.Synth.update W coin T z op₀

theorem at_depth {n : ℕ} (x : Label p W n) (hit : reader (tags n x) = op₀) :
    reader (tags n (put x)) = op₀ ∧
    (Control.Structural.tick (R).tree n A i).eval Z (EuclideanSpace.single x 1) =
      EuclideanSpace.single (put x) 1 := by
  refine stable_column _ (fun y : Label p W n => reader (tags n y)) op₀ put ?_ ?_ ?_ x hit
  · exact save_twice _ _ _ _ _
  · intro y s r same
    rw [← Coherent.row a j cap z h₀ T A i y s,← Coherent.row a j cap z h₀ T A i y r]
    exact Pulse.run_restrict V T G b₀ ops A i y Z s r same
  · intro y ok s
    change reader (tags n y) = op₀ at ok
    rw [← Coherent.row a j cap z h₀ T A i y s,ok]
    exact (Coherent.select V T G b₀ W n user ct idx).row s y

local notation "pad" => Stage.pad (I:=Physical.Base p W) Z (Routed.Joint.Run.height R) (2*Q)
local notation "actual" => Label p W (Routed.Joint.Run.height R)

theorem at_height (x : actual) (hit : reader (tags (2*Q) (pad x)) = op₀) :
    ∃ y : actual, pad y = put (pad x) ∧ reader (tags (2*Q) (pad y)) = op₀ ∧
      (Control.Structural.tick (R).tree (R).height A i).eval Z (EuclideanSpace.single x 1) =
        EuclideanSpace.single y 1 := by
  have fit := Coherent.source_fits a j cap z h₀ T Ietf.fipsPrimitives
  have inj : Function.Injective pad := Coherent.Synth.padUnique Z (R).fits
  have along := Routed.Joint.Switch.pad_tick Z (R).tree fit (R).fits A i
  obtain ⟨stable,col⟩ := at_depth a j cap z coin T A i user ct idx (pad x) hit
  obtain ⟨y,hy,step⟩ := unpad_column along inj x (put (pad x)) col
  exact ⟨y,hy,by rw [hy,stable],step⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.SelectLive
