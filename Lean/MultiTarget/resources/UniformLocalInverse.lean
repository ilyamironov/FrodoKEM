import UniformLocalCost

/-! Exact adjoints within the local alphabet. Neither a matrix inverse
nor an oracle-specific circuit is required for the reverse sweep. -/
namespace Frodo.Security.SeedOnly.UniformGate.Local
open QuantumPuncture QuantumChallengeCell
open scoped Classical
noncomputable section
variable {H : Type} {w : ℕ}

def dagger : Local H w → Local H w
  | .t i => .tdg i
  | .tdg i => .t i
  | g => g

@[simp] theorem dagger_twice (g : Local H w) : g.dagger.dagger = g := by
  cases g <;> rfl

theorem dagger_price (a : ℕ) (g : Local H w) :
    g.dagger.gates a = g.gates a ∧ g.dagger.scratch a = g.scratch a := by
  cases g <;> exact ⟨rfl,rfl⟩

private theorem had_involutive (v : State Bool) : hadOne (hadOne v) = v := by
  change hadMap (hadMap v) = v
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (1:ℝ) / 2 := by
    rw [← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),one_div]
  have c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1:ℂ) / 2 := by
    rw [← Complex.ofReal_mul,h]; norm_num
  ext i
  cases i
  · simp only [hadMap,WithLp.ofLp_toLp,ite_true,Bool.false_eq_true,ite_false]
    linear_combination (2 * v false) * c
  · simp only [hadMap,WithLp.ofLp_toLp,ite_true,Bool.false_eq_true,ite_false]
    linear_combination (2 * v true) * c

private theorem had_symm : hadOne.symm = hadOne := by
  apply LinearIsometryEquiv.ext
  intro v
  exact hadOne.symm_apply_eq.mpr (had_involutive v).symm

variable [Fintype H]

private theorem act_symm {A B : Type} [Fintype A] [Fintype B] (f : A → Unitary B) :
    (act f).symm = act (fun a => (f a).symm) := by
  apply LinearIsometryEquiv.ext
  intro v
  apply (act f).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext ⟨a,b⟩
  change v (a,b) = f a ((f a).symm (WithLp.toLp 2 (fun j => v (a,j)))) b
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem onWire_symm (i : Fin w) (U : Unitary Bool) :
    (onWire (H:=H) i U).symm = onWire i U.symm := by
  simp only [onWire,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_symm,act_symm]
  ext v i
  rfl

theorem run_dagger (g : Local H w) : g.dagger.run = g.run.symm := by
  cases g with
  | x i => simp only [dagger,run,toggleGate,LinearIsometryEquiv.piLpCongrLeft_symm];rfl
  | cx c i =>
    simp only [dagger,run]
    split
    · simp only [toggleGate,LinearIsometryEquiv.piLpCongrLeft_symm];rfl
    · rfl
  | ccx a b i =>
    simp only [dagger,run]
    split
    · simp only [toggleGate,LinearIsometryEquiv.piLpCongrLeft_symm];rfl
    · rfl
  | had i => simp only [dagger,run,onWire_symm,had_symm]
  | t i => simp only [dagger,run,onWire_symm]
  | tdg i => simp only [dagger,run,onWire_symm,LinearIsometryEquiv.symm_symm]
  | read => simp only [dagger,run,toggleGate,LinearIsometryEquiv.piLpCongrLeft_symm];rfl
  | swap => simp only [dagger,run,swapGate,LinearIsometryEquiv.piLpCongrLeft_symm];rfl

end
end Frodo.Security.SeedOnly.UniformGate.Local
