import WideBoot
import WidePortSparse
import PrepLift

/-! A common sparse register. Two disjoint zero-filled work areas share
the source bits and physical port. A permutation of the wire names lets
each device see its own contiguous register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

namespace Common
open QuantumChallengeCell
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def exchange (p : Profile) (k l a : ℕ) :
    Bits (l+1) × Register p (a+(k+1)) ≃ Bits (k+1) × Register p (a+(l+1)) :=
  ((Equiv.refl _).prodCongr (Fetch.view p a k).symm).trans
    ((show Bits (l+1) × Bits a × Register p (k+1) ≃ Bits (k+1) × Bits a × Register p (l+1) from
      ⟨fun x => (x.2.2.2,x.2.1,x.2.2.1,x.1),fun y => (y.2.2.2,y.2.1,y.2.2.1,y.1),
        fun _ => rfl,fun _ => rfl⟩).trans ((Equiv.refl _).prodCongr (Fetch.view p a l)))

abbrev Space (p : Profile) (n l : ℕ) := Bits (l+1) × WidePort.Full.Target p n
def embed (l : ℕ) (x : Register p n) : Space p n l := ((fun _ => false),store x)
theorem unique (l : ℕ) : Function.Injective (embed (p:=p) (n:=n) l) :=
  fun _ _ eq => injective (congrArg Prod.snd eq)

def view (p : Profile) (n l : ℕ) :
    Space p n l ≃ Bits (extra p) × Register p ((portWidth p+n)+(l+1)) :=
  exchange p (portWidth p+2) l (portWidth p+n)

theorem view_label (l : ℕ) (x : Register p n) :
    view p n l (embed l x) =
      ((fun _ => false),Fetch.view p (portWidth p+n) l (UniformGate.binary p n x,initial p _)) := by
  rw [embed,binary_store]
  simp only [view,exchange,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
  rfl

def transfer (e : K ≃ I × J) (U : Unitary J) : Unitary K :=
  let r := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  r.trans ((act fun _ : I => U).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm))

theorem reserve_entry (x y : I × J) (U : Unitary J) :
    prepared (act fun _ : I => U) x y =
      if x.1 = y.1 then prepared U x.2 y.2 else 0 := by
  classical
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  rw [prepared,act_apply]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply congrArg (fun s => U s j)
    ext z
    simp
  · rw [ite_eq_right h]
    trans U 0 j
    · apply congrArg (fun s => U s j)
      ext z
      simp [Ne.symm h]
    · simp

theorem entry (e : K ≃ I × J) (x y : K) (U : Unitary J) :
    prepared (transfer e U) x y =
      if (e x).1 = (e y).1 then prepared U (e x).2 (e y).2 else 0 := by
  rw [← reserve_entry]
  let r := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : r (EuclideanSpace.single x 1) = EuclideanSpace.single (e x) 1 := by
    ext z
    change EuclideanSpace.single x (1 : ℂ) (e.symm z) = _
    simp [Equiv.symm_apply_eq]
  change act (fun _ : I => U) (r (EuclideanSpace.single x 1)) (e y) = _
  rw [eq]
  apply congrArg (fun z => act (fun _ : I => U) z (e y))
  ext i
  simp

theorem readout (e : K ≃ I × J) (x y : K) (U : Unitary J)
    (hy : prepared (transfer e U) x y ≠ 0) :
    prepared U (e x).2 (e y).2 ≠ 0 := by
  rw [entry] at hy
  split at hy
  · exact hy
  · contradiction

end Common

end
end Frodo.Security.SeedOnly.UniformGate.Wide
