import MatBoundarySum

/-! # Phase-free state preparation

Swap the designated initial label with an unflagged anchor, reflect
it to the flagged target and undo the flag. No normalization by an
input-dependent amplitude occurs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open QuantumPuncture RewindAmplify
open scoped Classical InnerProductSpace
noncomputable section
variable {K : Type} [Fintype K] (flip : Equiv.Perm K) (k j : K) (v : State K)

def launch : Unitary K :=
  (permute (Equiv.swap k j)).trans
    ((mirror (fun _ : Unit => EuclideanSpace.single j 1)
      (fun _ => permute flip v)).trans (permute flip).symm)

theorem launch_ok (unit : ‖v‖ = 1)
    (off : inner ℂ (EuclideanSpace.single j 1) (permute flip v) = 0) :
    prepared (launch flip k j v) k = v := by
  have step : permute (Equiv.swap k j) (EuclideanSpace.single k 1) =
      EuclideanSpace.single j 1 := by
    ext x
    change EuclideanSpace.single k (1:ℂ) ((Equiv.swap k j).symm x) = _
    have eq : (Equiv.swap k j).symm x = k ↔ x = j := by rw [Equiv.symm_apply_eq,Equiv.swap_apply_left]
    simp only [PiLp.single_apply,eq]
  have same : inner ℂ (EuclideanSpace.single j (1:ℂ)) (EuclideanSpace.single j 1) =
      inner ℂ (permute flip v) (permute flip v) := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simp [unit]
  rw [prepared, launch, LinearIsometryEquiv.trans_apply,step,LinearIsometryEquiv.trans_apply,
    mirror_apply (fun _ : Unit => EuclideanSpace.single j 1)
      (fun _ => permute flip v) (fun _ _ => same) (fun _ _ => off) (),
    LinearIsometryEquiv.symm_apply_apply]

def bootPair : State K := EuclideanSpace.single j 1 + permute flip v

theorem launch_sum (unit : ‖v‖ = 1)
    (off : inner ℂ (EuclideanSpace.single j 1) (permute flip v) = 0) (x : State K) :
    let y := permute (Equiv.swap k j) x
    let z := bootPair flip j v
    launch flip k j v x = (permute flip).symm (inner ℂ z y • z - y) := by
  intro y z
  have cols (a b : Unit) : inner ℂ z z = if a = b then 2 else 0 := by
    dsimp only [z,bootPair]
    rw [inner_add_left,inner_add_right,inner_add_right,off,inner_eq_zero_symm.mp off,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simp [unit,one_add_one_eq_two]
  have eq := mirror_sum (fun _ : Unit => EuclideanSpace.single j 1)
    (fun _ => permute flip v) cols y
  rw [Fintype.sum_unique] at eq
  exact congrArg (permute flip).symm eq

end
end Frodo.Security.SeedOnly.UniformGate.Physical
