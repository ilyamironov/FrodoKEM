import MatHeaderAlong
import Mathlib.Logic.Equiv.Fintype

/-! Exact extensions on the image of an injection. These are semantic
    unitaries, with no claim of a local gate decomposition. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open QuantumPuncture
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I K : Type} [Fintype I] [Fintype K]

section
variable (e : I → K) (inj : Function.Injective e) (U : Unitary I)

private def restrict : State K →ₗ[ℂ] State I where
  toFun x := WithLp.toLp 2 fun i => x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def update : State K →ₗ[ℂ] State K where
  toFun x := WithLp.toLp 2 (Function.extend e (U (restrict e x)) x)
  map_add' x y := by
    ext k
    by_cases h : ∃ i, e i = k <;> simp [Function.extend_def,h]
  map_smul' a x := by
    ext k
    by_cases h : ∃ i, e i = k <;> simp [Function.extend_def,h]

include inj in
private theorem changed (x : State K) :
    restrict e (update e U x) = U (restrict e x) := by
  ext i
  exact inj.extend_apply _ _ _

include inj in
private theorem measure (x : State K) :
    ‖x‖^2 = ‖restrict e x‖^2 + ∑ k : {k : K // k ∉ Set.range e}, ‖x k.val‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : K => ℂ),PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ Set.range e) (fun k => ‖x k‖^2)]
  apply congrArg (· + _)
  symm
  rw [Subsingleton.elim (Subtype.fintype (fun k => k ∈ Set.range e)) (Set.fintypeRange e)]
  apply Fintype.sum_equiv (Equiv.ofInjective e inj)
  intro i
  rfl

private def operator : State K →ₗᵢ[ℂ] State K where
  toLinearMap := update e U
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [measure e inj (update e U x),changed e inj,U.norm_map,measure e inj x]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro k _
    have eq : update e U x k.val = x k.val :=
      Function.extend_apply' _ _ _ k.property
    rw [eq]

/-- Apply a unitary on a set of embedded labels and the identity
    on every other label. -/
def extend : Unitary K :=
  let v := operator e inj U
  LinearIsometryEquiv.ofSurjective v
    (LinearMap.surjective_of_injective (f:=v.toLinearMap) v.injective)

theorem extend_along : Physical.HeaderGate.Along e U (extend e inj U) := by
  intro s t eq i
  have h : restrict e t = s := by ext j; exact eq j
  have u := changed e inj U t
  rw [h] at u
  exact congrArg (fun w : State I => w i) u

theorem extend_outside (t : State K) (k : K) (off : k ∉ Set.range e) :
    extend e inj U t k = t k :=
  Function.extend_apply' _ _ _ off
end

section
variable (e f : I → K) (ie : Function.Injective e) (jf : Function.Injective f)

/-- Simultaneous transport between two embeddings, allowing overlap. -/
def between : Unitary K :=
  let perm := ((Equiv.ofInjective f jf).symm.trans (Equiv.ofInjective e ie)).extendSubtype
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ perm.symm

theorem between_along (s : State I) (t : State K) (eq : ∀ i, t (e i) = s i) (i : I) :
    between e f ie jf t (f i) = s i := by
  let perm := (Equiv.ofInjective f jf).symm.trans (Equiv.ofInjective e ie)
  change t (perm.extendSubtype (f i)) = _
  rw [Equiv.extendSubtype_apply_of_mem perm _ (show f i ∈ Set.range f from ⟨i,rfl⟩)]
  change t (e ((Equiv.ofInjective f jf).symm ((Equiv.ofInjective f jf) i))) = _
  rw [Equiv.symm_apply_apply,eq]
end

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
