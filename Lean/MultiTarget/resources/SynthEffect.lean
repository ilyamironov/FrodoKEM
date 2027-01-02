import SynthFront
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

section
variable {I Y : Type} [Fintype I] [Fintype Y] (wt : I → ℕ) (b : Y) (f : I → Y)

theorem save_visible (r d : ℕ) (x : Control.Space I Y d) :
    Control.visible I Y d ((Move.save wt b f r d).pull x) = Control.visible I Y d x := by
  induction d generalizing r with
  | zero => rw [SynthField.save_off wt b f r (Nat.zero_le _) x]
  | succ d ih =>
    cases r with
    | zero => rfl
    | succ r => exact ih r x.2

end

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx) (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l

def update (o : Pulse.Output p w u) (x : Label p w d) : Label p w d :=
  match o with
  | some (.select i ct,j) => (select V T G b₀ w d i ct j).pull x
  | _ => x

theorem unchanged (o : Pulse.Output p w u) (x : Label p w d) :
    Control.visible _ _ d (update w coin T z o x) = Control.visible _ _ d x := by
  unfold update
  split
  · exact save_visible _ _ _ _ _ _
  · rfl

theorem update_cost (o : Pulse.Output p w u) (x : Label p w d) :
    Physical.cost p w d (update w coin T z o x) = Physical.cost p w d x :=
  congrArg (SparseDB.right SparseDB.weight) (unchanged w coin T z o x)

theorem result (o : Pulse.Output p w u) (x : Label p w d)
    (hx : Physical.cost p w d x ≤ B) (y : Label p w d) (hy : Physical.cost p w d y ≤ B) :
    front cx w q k l le coin T z ok hk o (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) 1)
      ((E).label (update w coin T z o y)) =
        output V T G b₀ d o (EuclideanSpace.single x 1) y := by
  rw [front_ok _ _ _ _ _ _ _ _ _ _ _ _ _ hx _ ((update_cost _ _ _ _ _ _).le.trans hy)]
  rcases o with _|⟨op,j⟩
  · rfl
  cases op with
  | select i ct => exact ((select V T G b₀ w d i ct j).row _ y).symm
  | _ => rfl

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
