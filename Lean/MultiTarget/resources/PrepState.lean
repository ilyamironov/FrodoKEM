import PrepLift
import ControlBranch

/-! The source preparation is run on its own wires. The response,
database and all history registers start at specified basis labels. -/
namespace Frodo.Security
open QuantumPuncture Rewind RewindAmplify QuantumChallengeCell
open Frodo.KEM (Profile)
open Figure5Expansion
open GHS25.Selector.Multiplex (relabel)
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq
variable {p : Profile} {I Z D M Y : Type} [Fintype I] [Fintype Z] [Fintype D]
  [Fintype M] [Fintype Y]

namespace Shared.Circuit

def transpose : Circuit p (D × Z) → Circuit p (Z × D)
  | .fixed U => .fixed (relabel (Equiv.prodComm _ _) U)
  | @Circuit.lookup _ _ _ H _ b e code => .lookup (H:=H) (b:=b)
      ((Equiv.prodComm _ _).trans e) code
  | .seq a b => .seq a.transpose b.transpose
  | .inverse a => .inverse a.transpose

theorem transpose_charge (a : Circuit p (D × Z)) (x y : ℕ) :
    a.transpose.charge x y = a.charge x y := by
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb => rw [transpose,charge,charge,ha,hb]
  | inverse a ha => exact ha

theorem transpose_run (a : Circuit p (D × Z)) (T : Table p) :
    a.transpose.run T = relabel (Equiv.prodComm _ _) (a.run T) := by
  induction a with
  | fixed => rfl
  | lookup e code =>
    apply LinearIsometryEquiv.ext
    intro ψ
    ext ⟨z,d⟩
    rw [transpose,run,run]
    simp only [query,relabel,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | seq a b ha hb =>
    rw [transpose,run,ha,hb,run]
    apply LinearIsometryEquiv.ext
    intro ψ
    ext ⟨z,d⟩
    rfl
  | inverse a ha =>
    rw [transpose,run,ha,run]
    rfl

theorem reserve_prepared (a : Circuit p I) (T : Table p) (y : Y) (i : I) :
    prepared ((a.reserve Y).run T) (y,i) = Control.wrap y (prepared (a.run T) i) := by
  rw [reserve_run]
  ext ⟨t,j⟩
  let v : State (Y × I) := EuclideanSpace.single (y,i) (1:ℂ)
  let u : State I := (WithLp.equiv 2 _).symm fun k => v (t,k)
  change a.run T u j = if t = y then prepared (a.run T) i j else 0
  by_cases h : t = y
  · have hu : u = EuclideanSpace.single i (1:ℂ) := by
      ext k
      simp [u,v,PiLp.single_apply,h]
    rw [hu,ite_eq_left h]; rfl
  · have hu : u = 0 := by
      ext k
      simp [u,v,h]
    rw [hu,ite_eq_right h,map_zero]
    rfl

def history (Y : Type) [Fintype Y] (a : Circuit p I) : (n : ℕ) → Circuit p (Control.Space I Y n) :=
  Nat.rec (motive := fun d => Circuit p (Control.Space I Y d)) a (fun _ prev => prev.reserve Y)

theorem history_charge (Y : Type) [Fintype Y] (a : Circuit p I) (n x y : ℕ) :
    (a.history Y n).charge x y = a.charge x y := by
  induction n with
  | zero => rfl
  | succ n ih => exact (reserve_charge Y (a.history Y n) x y).trans ih

end Shared.Circuit

namespace SeedOnly.Prep

def bankState (d : D) (ψ : State Z) : State (Z × D) :=
  WithLp.toLp 2 fun x => if x.2 = d then ψ x.1 else 0

def start (y : Y) (i : I) : (n : ℕ) → Control.Space I Y n :=
  Nat.rec (motive := fun d => Control.Space I Y d) i (fun _ prev => (y,prev))

theorem history_prepared (a : Shared.Circuit p I) (T : Table p) (y : Y) (i : I) (n : ℕ) :
    prepared ((a.history Y n).run T) (start y i n) = Control.blank y (prepared (a.run T) i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((a.history Y n).reserve_prepared T y (start y i n)).trans
      (congrArg (Control.wrap y) ih)

theorem bank_prepared (a : Shared.Circuit p Z) (T : Table p) (z : Z) (d : D) :
    prepared ((a.reserve D).transpose.run T) (z,d) = bankState d (prepared (a.run T) z) := by
  rw [Shared.Circuit.transpose_run]
  let e := Equiv.prodComm Z D
  let W := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have ho : W (EuclideanSpace.single (z,d) 1) = EuclideanSpace.single (d,z) 1 := by
    ext ⟨x,y⟩
    change EuclideanSpace.single (z,d) (1:ℂ) (y,x) = _
    simp [PiLp.single_apply,and_comm]
  change W.symm ((a.reserve D).run T (W (EuclideanSpace.single (z,d) 1))) = _
  rw [ho]
  change W.symm (prepared ((a.reserve D).run T) (d,z)) = _
  rw [Shared.Circuit.reserve_prepared]
  ext ⟨i,j⟩
  rfl

def setup (M D Y : Type) [Fintype M] [Fintype D] [Fintype Y] (n : ℕ)
    (a : Shared.Circuit p Z) : Shared.Circuit p (Control.Space (M × Z × D) Y n) :=
  (((a.reserve D).transpose).reserve M).history Y n

theorem prefix_charge (n : ℕ) (a : Shared.Circuit p Z) (x y : ℕ) :
    (setup M D Y n a).charge x y = a.charge x y := by
  rw [setup,Shared.Circuit.history_charge,Shared.Circuit.reserve_charge,
    Shared.Circuit.transpose_charge,Shared.Circuit.reserve_charge]

theorem prefix_prepared (a : Shared.Circuit p Z) (T : Table p)
    (m : M) (y : Y) (d : D) (z : Z) (n : ℕ) :
    prepared ((setup M D Y n a).run T) (start y (m,z,d) n) =
      Control.blank y (Branch.put m (bankState d (prepared (a.run T) z))) n := by
  rw [setup,history_prepared,Shared.Circuit.reserve_prepared,bank_prepared]
  rfl

end SeedOnly.Prep
end
end Frodo.Security
