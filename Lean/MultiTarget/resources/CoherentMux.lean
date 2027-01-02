import WideJoin
import PulseProgram

/-! Compute a word of operand bits, use it as a coherent control register,
then erase it. Row stability is needed only on the selected rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}

variable {I J F : Type} [Fintype I] [Fintype J] [Fintype F]
abbrev Word (F : Type) := F → Bool

def clean (F : Type) (x : J) : Word F × J := (fun _ => false,x)

theorem clean_inj : Function.Injective (clean F : J → _) := fun _ _ h => congrArg Prod.snd h

def shift (f : J → Word F) (x : Word F × J) : Word F × J :=
  (fun i => x.1 i ^^ f x.2 i, x.2)

theorem twice (f : J → Word F) : Function.Involutive (shift f) := by
  rintro ⟨a,x⟩
  ext i <;> simp [shift]

def load (f : J → Word F) : Unitary (Word F × J) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twice f).toPerm

def dispatch (f : J → Word F) (body : Word F → Unitary J) :=
  ((load f).trans (act body)).trans (load f).symm

theorem entry (f : J → Word F) (body : Word F → Unitary J) (x y : J) :
    dispatch f body (EuclideanSpace.single (clean F x) 1) (clean F y) =
      if f x = f y then body (f y) (EuclideanSpace.single x 1) y else 0 := by
  let v := load f (EuclideanSpace.single (clean F x) 1)
  have pt (u : Word F) (z : J) : v (u,z) = if f x = u ∧ x = z then 1 else 0 := by
    change EuclideanSpace.single (clean F x) (1 : ℂ) (shift f (u,z)) = _
    have eq : clean F x = shift f (u,z) ↔ f x = u ∧ x = z := by
      rw [← (twice f).eq_iff]
      simp [clean,shift]
    simp [eq,eq_comm (a:=shift f (u,z))]
  have last : shift f (clean F y) = (f y,y) := by simp [clean,shift]
  rw [dispatch,LinearIsometryEquiv.trans_apply,load,LinearIsometryEquiv.piLpCongrLeft_symm]
  change act body v (shift f (clean F y)) = _
  rw [last,act_apply]
  split
  next h =>
    apply congrArg (fun a => body (f y) a y)
    ext i
    simp [pt,h,eq_comm (a:=x)]
  next h =>
    have zero : (WithLp.toLp 2 (fun i => v (f y,i)) : State J) = 0 := by
      ext i
      simp [pt,h]
    change body (f y) (WithLp.toLp 2 (fun i => v (f y,i))) y = _
    rw [zero,map_zero]
    rfl

/-- Off-diagonal input histories with different instructions give zero
amplitude. A guard is allowed to change the as-yet unread record. -/
theorem coherent_entry (e : I → J) (f : J → Word F) (body : Word F → Unitary J)
    (U : Unitary I) (x y : I)
    (row : ∀ v t : State I, (∀ z, f (e z) = f (e y) → v z = t z) → U v y = U t y)
    (same : f (e x) = f (e y) →
      body (f (e y)) (EuclideanSpace.single (e x) 1) (e y) =
        U (EuclideanSpace.single x 1) y) :
    dispatch f body (EuclideanSpace.single (clean F (e x)) 1) (clean F (e y)) =
      U (EuclideanSpace.single x 1) y := by
  rw [entry]
  split
  · exact same ‹_›
  next h =>
    rw [row _ 0 (fun z hz => by
      have ne : x ≠ z := by rintro rfl; exact h hz
      simp [ne]),map_zero]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
