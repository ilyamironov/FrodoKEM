import MatHeaderPair

/-! Send the part on a chosen pair to the first coordinate. The case
of a single index corrects the phase of a surviving entry. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
open QuantumPuncture
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I : Type} [Fintype I]

open scoped ComplexConjugate

/-- Complex rank-one Householder update. Lean sets the inverse of zero
to zero, so a zero displacement gives the identity. -/
def reflector (d : State I) (a : ℂ) : State I →ₗ[ℂ] State I :=
  LinearMap.id - (a⁻¹ • innerₛₗ ℂ d).smulRight d

theorem reflector_apply (d : State I) (a : ℂ) (v : State I) :
    reflector d a v = v - (a⁻¹ * ⟪d,v⟫_ℂ) • d := rfl

private theorem energy (x y : State I) (h : ‖x‖ = ‖y‖) :
    ⟪x-y,x-y⟫_ℂ = ⟪x-y,x⟫_ℂ + conj ⟪x-y,x⟫_ℂ := by
  rw [inner_conj_symm]
  simp only [inner_sub_left,inner_sub_right]
  simp only [inner_self_eq_norm_sq_to_K,h]
  ring

private theorem preserve (d : State I) (a : ℂ)
    (h : ⟪d,d⟫_ℂ = a + conj a) (u v : State I) :
    ⟪reflector d a u, reflector d a v⟫_ℂ = ⟪u,v⟫_ℂ := by
  by_cases ha : a = 0
  · simp [reflector_apply,ha]
  rw [reflector_apply,reflector_apply,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_sub_right,inner_smul_right,inner_smul_right,h]
  let b := a⁻¹ * ⟪d,u⟫_ℂ
  let c := a⁻¹ * ⟪d,v⟫_ℂ
  have hu : ⟪u,d⟫_ℂ = conj (a*b) := by
    rw [show a*b = ⟪d,u⟫_ℂ by simp [b,ha],inner_conj_symm]
  have hv : ⟪d,v⟫_ℂ = a*c := by simp [c,ha]
  change ⟪u,v⟫_ℂ - c * ⟪u,d⟫_ℂ - conj b * (⟪d,v⟫_ℂ - c * (a + conj a)) = _
  rw [hu,hv,map_mul]
  ring

def householder (x y : State I) (h : ‖x‖ = ‖y‖) : Unitary I :=
  onto ((reflector (x-y) ⟪x-y,x⟫_ℂ).isometryOfInner
    (preserve _ _ (energy x y h)))

theorem householder_apply (x y : State I) (h : ‖x‖ = ‖y‖) (v : State I) :
    householder x y h v = v - ((⟪x-y,x⟫_ℂ)⁻¹ * ⟪x-y,v⟫_ℂ) • (x-y) := rfl

theorem householder_hit (x y : State I) (h : ‖x‖ = ‖y‖) :
    householder x y h x = y := by
  rw [householder_apply]
  by_cases e : ⟪x-y,x⟫_ℂ = 0
  · have z := energy x y h
    rw [e,map_zero,add_zero,inner_self_eq_zero,sub_eq_zero] at z
    simp [z]
  rw [inv_mul_cancel₀ e,one_smul,sub_sub_cancel]

theorem unit_map (x y : State I) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : Unitary I, U x = y :=
  ⟨_,householder_hit x y (hx.trans hy.symm)⟩

def toPivot (x : State I) (i : I) : Unitary I :=
  householder x ((‖x‖ : ℂ) • point i) (by simp [norm_smul,point])

theorem toPivot_hit (x : State I) (i : I) :
    toPivot x i x = (‖x‖ : ℂ) • point i := householder_hit _ _ _

theorem direct (x : State I) (i : I) :
    ∃ U : Unitary I, U x = (‖x‖ : ℂ) • point i :=
  ⟨_,toPivot_hit x i⟩

def pivot (i j : I) : Pair i j := ⟨i,.inl rfl⟩

def rotate (i j : I) (x : State I) : Step I :=
  ⟨i,j,toPivot (cut i j x) (pivot i j)⟩

theorem rotate_eq (i j : I) (x : State I) :
    cut i j ((rotate i j x).gate x) = (‖cut i j x‖ : ℂ) • point (pivot i j) :=
  ((rotate i j x).inside x).trans (toPivot_hit _ (pivot i j))

theorem eliminate (i j : I) (ne : j ≠ i) (x : State I) :
    (rotate i j x).gate x j = 0 := by
  let k : Pair i j := ⟨j,.inr rfl⟩
  have e : k ≠ pivot i j := fun h => ne (congrArg Subtype.val h)
  change cut i j ((rotate i j x).gate x) k = 0
  rw [rotate_eq]
  simp [point,e]

theorem normalize (i : I) (x : State I) (unit : ‖x‖ = 1)
    (zero : ∀ j, j ≠ i → x j = 0) : (rotate i i x).gate x = point i := by
  have norm : ‖cut i i x‖ = 1 := by
    have h := measure i i x
    rw [unit,Finset.sum_eq_zero (fun j _ => by rw [zero _ (fun e => j.property (.inl e))]; simp),
      add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h.symm
  ext j
  by_cases e : j = i
  · subst j
    change cut i i ((rotate i i x).gate x) (pivot i i) = _
    rw [rotate_eq,norm]
    simp [point]
  · rw [(rotate i i x).outside x j e e,zero j e]
    simp [point,e]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
