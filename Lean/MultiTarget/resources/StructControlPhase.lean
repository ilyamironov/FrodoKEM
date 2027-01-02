import PhysSuffix
import UniformLocalInverse

/-! The exact controlled Hadamard uses a change of basis and a single
CNOT. The change of basis intertwines H and X including global phase. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open QuantumPuncture Local
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 6000

def ζ := Complex.exp (((Real.pi/4:ℝ) : ℂ) * Complex.I)
def k := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem k_sq : k*k = 1/2 := by
  simp only [k,←Complex.ofReal_mul,←mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem ζ_eq : ζ = k*(1+Complex.I) := by
  have a : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [ζ,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,
    Real.cos_pi_div_four,Real.sin_pi_div_four,a]
  unfold k
  ring

theorem ζ_sq : ζ*ζ = Complex.I := by
  rw [ζ,←Complex.exp_add,←add_mul,←Complex.ofReal_add,
    show (Real.pi/4+Real.pi/4) = Real.pi/2 by ring,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

theorem phaseAt (s : State Bool) (b : Bool) :
    phaseOne s b = if b then ζ*s true else s false := by
  cases b <;> rfl

theorem phaseInvAt (s : State Bool) (b : Bool) :
    phaseOne.symm s b = if b then ζ⁻¹*s true else s false := by
  have h := congrArg (fun v : State Bool => v b) (phaseOne.apply_symm_apply s)
  change phaseOne (phaseOne.symm s) b = s b at h
  rw [phaseAt] at h
  cases b
  · exact h
  · change ζ * phaseOne.symm s true = s true at h
    change _ = ζ⁻¹ * s true
    rw [← h,inv_mul_cancel_left₀ (show ζ ≠ 0 from Complex.exp_ne_zero _)]

def sqPhase (s : State Bool) := phaseOne (phaseOne s)

def orient (s : State Bool) :=
  sqPhase (hadOne (phaseOne (hadOne (phaseOne.symm (phaseOne.symm s)))))

private theorem phase2 (s : State Bool) (b : Bool) :
    sqPhase s b = if b then Complex.I*s true else s false := by
  cases b <;> simp [sqPhase,phaseAt,←mul_assoc,ζ_sq]

private theorem inverse2 (s : State Bool) (b : Bool) :
    phaseOne.symm (phaseOne.symm s) b = if b then -Complex.I*s true else s false := by
  cases b <;> simp [phaseInvAt,←mul_assoc,←mul_inv,ζ_sq,Complex.inv_I]

private theorem had (s : State Bool) (b : Bool) :
    hadOne s b = k*(if b then s false - s true else s false + s true) := rfl

theorem orient_had (s : State Bool) (b : Bool) :
    orient (hadOne s) b = orient s (!b) := by
  cases b <;>
    simp only [orient,phase2,had,phaseAt,inverse2,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,ζ_eq] <;>
    ring_nf <;>
    simp only [Complex.I_sq,Complex.I_pow_three,
      show k^2 = 1/2 by rw [pow_two,k_sq], show k^3 = k/2 by rw [pow_succ,pow_two,k_sq];ring,
      show k^4 = 1/4 by rw [show 4 = 2+2 from rfl,pow_add,pow_two,k_sq];norm_num] <;> ring

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
