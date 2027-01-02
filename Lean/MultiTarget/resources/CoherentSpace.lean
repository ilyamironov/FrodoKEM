import CoherentMove
import CoherentGuardGate

/-! Each selected operation is checked on the common sparse register up
to the extra occupied slot. A reversible postprocessing permutation can
be composed without an assumption about out-of-range encodings. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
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

abbrev Space (p : Profile) (w q k l : ℕ) :=
  Wide.Common.Space p (BitSparse.width p w q (reserveSize p w q k)+1) l

def plus : Layout (Physical.cost p w d) B (Space p w q k l) where
  label := (E).label
  faithful := fun x y hx hy eq =>
    (BitSparse.enlarged cx w q S le).faithful x y (hx.trans (Nat.le_succ _))
      (hy.trans (Nat.le_succ _)) (Wide.Common.unique l eq)

structure Piece (U : Unitary (Label p w d)) where
  run : Unitary (Space p w q k l)
  ok : ∀ x, Physical.cost p w d x ≤ B → ∀ y, Physical.cost p w d y ≤ B →
    run (@EuclideanSpace.single _ ℂ _ (Classical.typeDecidableEq _) ((E).label x) 1) ((E).label y) = U (EuclideanSpace.single x 1) y

variable {w q k l} {U V : Unitary (Label p w d)}

def permute (m : Move (Physical.cost p w d) U) : Piece cx w q k l le U :=
  ⟨m.physical (plus cx w q k l le),m.single (plus cx w q k l le)⟩

def after (a : Piece cx w q k l le U) (m : Move (Physical.cost p w d) V) :
    Piece cx w q k l le (U.trans V) :=
  ⟨a.run.trans (m.physical (plus cx w q k l le)),
    fun x hx => m.finish (plus cx w q k l le) (V:=U) («B»:=a.run) x (a.ok x hx)⟩

variable (w q k l)
def direct (ok : BitRecord.Select.Aligned cx) (s : Step p w d) :
    Piece cx w q k l le (BitSparse.Packed.meaning w H T s) where
  run := (execute w q k l le coin s).run T
  ok x hx y hy := by
    have h := Wide.Common.Direct.scalar cx w q k l le coin T ok s x hx y hy
    change ((execute w q k l le coin s).run T) ((E).pack (EuclideanSpace.single x 1)) ((E).label y) = _ at h
    rw [(E).single] at h
    exact h

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
