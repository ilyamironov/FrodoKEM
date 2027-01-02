import CoherentDetect

/-! The selector, detector and sparse database all start blank.
Boot initializes the work-wire encoding while keeping the selector clean. -/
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


open BitSparse.Packed (reserveSize)
open Wide.Common (layout)

theorem inner_within (p : Profile) [LinearOrder (Derive p)] (w : ℕ) :
    SparseDB.Within (SparseDB.right (SparseDB.weight (X:=Derive p) (R:=Seed p))) 0
      (Branch.put (Stage.blank p)
        (emptyInit (EuclideanSpace.single (Source.blank p w false) 1))) := by
  rintro ⟨r,i⟩ hi
  simp only [Branch.put,WithLp.ofLp_toLp]
  split
  · exact SparseDB.empty_within _ i hi
  · rfl

variable (F : Type) [Fintype F]
variable (cx : Address (Derive p) (addressWidth p))
variable (w q k l : ℕ) (le : d ≤ 2*q) (h : PrivateCoins.Tape p) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "L" => layout cx w q S l le

def boot (p : Profile) (w q k l : ℕ) (h : PrivateCoins.Tape p) (T : Table p) :
    Unitary (Word F × Space p w q k l) :=
  passive F (Wide.Common.boot p (BitSparse.width p w q (reserveSize p w q k)+1) l h T)

def blank (p : Profile) (w q k l : ℕ) : Word F × Space p w q k l :=
  clean F (Wide.Common.blank p (BitSparse.width p w q (reserveSize p w q k)+1) l)

theorem passive_along {J : Type} [Fintype J] (V : Unitary J) :
    Physical.HeaderGate.Along (clean F) V (passive F V) := by
  intro s t right x
  change V (WithLp.toLp 2 (fun i => t (clean F i))) x = V s x
  apply congrArg (fun ψ => V ψ x)
  ext i
  exact right i

theorem start :
    prepared (boot F p w q k l h T) (blank F p w q k l) =
      (Extend.lift (clean_inj (F:=F)) L).pack
        (Control.blank (emptyEntry p w) (Branch.put (Stage.blank p)
          (emptyInit (EuclideanSpace.single (Source.blank p w false) 1))) d) := by
  let V := Wide.Common.boot p (BitSparse.width p w q S+1) l h T
  refine Extend.start clean_inj L (passive_along F V) (Wide.Common.blank p _ l) _ ?_
  rw [← Prep.bank_empty]
  refine Eq.trans ?_ (congrArg (L).pack
    (Routed.Joint.single_blank (emptyEntry p w) (Stage.blank p) (Source.blank p w false)
      (fun _ => none : DB (Derive p) (Seed p)) d).symm)
  erw [Layout.single]
  exact Wide.Common.begin_ok cx w q S l le T h

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
