import CoherentMux

/-! Permutations preserving occupancy can be restricted to an encoded
sparse register. The permutation is the identity outside the image. -/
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

open SparseDB
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {wt : I → ℕ}

structure Move (wt : I → ℕ) (U : Unitary I) where
  pull : Equiv.Perm I
  preserve : ∀ x, wt (pull x) = wt x
  row : ∀ s x, U s x = s (pull x)

namespace Move
variable {U : Unitary I}

def identical (wt : I → ℕ) : Move wt (LinearIsometryEquiv.refl ℂ _) :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

def spectator (Y : Type) [Fintype Y] (m : Move wt U) :
    Move (right (Y:=Y) wt) (act fun _ => U) where
  pull := (Equiv.refl _).prodCongr m.pull
  preserve x := m.preserve x.2
  row s x := m.row (Control.row s x.1) x.2

def history (Y : Type) [Fintype Y] (m : Move wt U) :
    (d : ℕ) → Move (recordWeight wt Y d) (Control.liftGate Y U d)
  | 0 => m
  | n+1 => spectator Y (history Y m n)

def save (wt : I → ℕ) (z : Y) (f : I → Y) :
    (r d : ℕ) → Move (recordWeight wt Y d) (Pulse.saveAt z f r d)
  | _,0 => by rw [Pulse.saveAt]; exact identical _
  | 0,n+1 => ⟨(Control.recordPerm z f n).symm,fun _ => rfl,fun _ _ => rfl⟩
  | r+1,n+1 => spectator Y (save wt z f r n)

variable {b : ℕ} (e : Layout wt b J)
def place : {x // wt x ≤ b} ≃ Set.range (fun x : {i // wt i ≤ b} => e.label x.val) :=
  Equiv.ofInjective _ (fun x y eq => Subtype.ext (e.faithful x y x.property y.property eq))

def physical (m : Move wt U) : Unitary J :=
  let r := m.pull.subtypePerm (p:=fun x => wt x ≤ b) (fun x => by rw [m.preserve])
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (r.extendDomain (place e)).symm

theorem at_label (m : Move wt U) (s : State J) (x : I) (hx : wt x ≤ b) :
    physical e m s (e.label x) = s (e.label (m.pull x)) := by
  let r := m.pull.subtypePerm (p:=fun x => wt x ≤ b) (fun x => by rw [m.preserve])
  change s (r.extendDomain (place e) ((place e ⟨x,hx⟩).val)) = _
  rw [Equiv.Perm.extendDomain_apply_image]
  rfl

theorem single (m : Move wt U) (x : I) (hx : wt x ≤ b) (y : I) (hy : wt y ≤ b) :
    physical e m (EuclideanSpace.single (e.label x) 1) (e.label y) =
      U (EuclideanSpace.single x 1) y := by
  rw [at_label e m _ y hy,m.row]
  have eq : e.label (m.pull y) = e.label x ↔ m.pull y = x :=
    ⟨e.faithful _ _ ((m.preserve y).le.trans hy) hx,congrArg _⟩
  simp [eq]

theorem finish (m : Move wt U) {V : Unitary I} {B : Unitary J}
    (x : I) (agree : ∀ y, wt y ≤ b →
      B (EuclideanSpace.single (e.label x) 1) (e.label y) = V (EuclideanSpace.single x 1) y)
    (y : I) (hy : wt y ≤ b) :
    (B.trans (physical e m)) (EuclideanSpace.single (e.label x) 1) (e.label y) =
      (V.trans U) (EuclideanSpace.single x 1) y := by
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,at_label e m _ y hy,m.row]
  exact agree _ ((m.preserve y).le.trans hy)

end Move

end
end Frodo.Security.SeedOnly.UniformGate.Coherent
