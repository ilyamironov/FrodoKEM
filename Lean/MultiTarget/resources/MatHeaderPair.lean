import SecurityProofs.Quantum.ExtractTransparency

/-! Two-level instructions act by a one- or two-dimensional complex
unitary. This alphabet allows exact arbitrary rotations. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
open QuantumPuncture
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I : Type} [Fintype I]

abbrev Pair (i j : I) := { k : I // k = i ∨ k = j }

structure Step (I : Type) [Fintype I] where
  i : I
  j : I
  u : Unitary (Pair i j)

def point (i : I) : State I := EuclideanSpace.single i 1

def cut (i j : I) : State I →ₗ[ℂ] State (Pair i j) where
  toFun x := WithLp.toLp 2 fun k => x k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def update (s : Step I) : State I →ₗ[ℂ] State I where
  toFun x := WithLp.toLp 2 fun k =>
    if hk : k = s.i ∨ k = s.j then s.u (cut s.i s.j x) ⟨k,hk⟩ else x k
  map_add' x y := by
    ext k
    by_cases h : k = s.i ∨ k = s.j <;> simp [h]
  map_smul' a x := by
    ext k
    by_cases h : k = s.i ∨ k = s.j <;> simp [h]

theorem changed (s : Step I) (x : State I) :
    cut s.i s.j (update s x) = s.u (cut s.i s.j x) := by
  ext k
  change (if hk : k.val = s.i ∨ k.val = s.j then s.u (cut s.i s.j x) ⟨k.val,hk⟩ else x k.val) = _
  rw [dite_eq_left k.property]

theorem untouched (s : Step I) (x : State I) (k : I) (a : k ≠ s.i) (b : k ≠ s.j) :
    update s x k = x k := by simp [update,a,b]

theorem measure (i j : I) (x : State I) :
    ‖x‖^2 = ‖cut i j x‖^2 + ∑ k : {k : I // ¬(k = i ∨ k = j)}, ‖x k.val‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ), PiLp.norm_sq_eq_of_L2 (fun _ : Pair i j => ℂ)]
  exact (Fintype.sum_subtype_add_sum_subtype (fun k => k = i ∨ k = j)
    (fun k => ‖x k‖^2)).symm

def Step.localMap (s : Step I) : State I →ₗᵢ[ℂ] State I where
  toLinearMap := update s
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [measure s.i s.j (update s x),changed,s.u.norm_map,measure s.i s.j x]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro k _
    rw [untouched s x _ (fun h => k.property (.inl h)) (fun h => k.property (.inr h))]

def onto {K : Type} [Fintype K] (f : State K →ₗᵢ[ℂ] State K) : Unitary K :=
  LinearIsometryEquiv.ofSurjective f
    (LinearMap.surjective_of_injective (f:=f.toLinearMap) f.injective)

def Step.gate (s : Step I) : Unitary I := onto s.localMap

theorem Step.outside (s : Step I) (x : State I) (k : I) (a : k ≠ s.i) (b : k ≠ s.j) :
    s.gate x k = x k := untouched s x k a b

theorem Step.inside (s : Step I) (x : State I) :
    cut s.i s.j (s.gate x) = s.u (cut s.i s.j x) := changed s x

theorem Step.fixed (s : Step I) (k : I) (a : k ≠ s.i) (b : k ≠ s.j) :
    s.gate (point k) = point k := by
  have h : cut s.i s.j (point k) = 0 := by
    ext m
    change point k m.val = 0
    rcases m with ⟨_,rfl|rfl⟩
    · simp [point,Ne.symm a]
    · simp [point,Ne.symm b]
  ext m
  by_cases e : m = s.i ∨ m = s.j
  · have he := s.inside (point k)
    rw [h,map_zero] at he
    exact congrArg (fun v : State (Pair s.i s.j) => v ⟨m,e⟩) (he.trans h.symm)
  · exact s.outside _ _ (fun a => e (.inl a)) (fun b => e (.inr b))

def run : List (Step I) → Unitary I
  | [] => LinearIsometryEquiv.refl ℂ _
  | s :: xs => s.gate.trans (run xs)

theorem append (xs ys : List (Step I)) (x : State I) :
    run (xs ++ ys) x = run ys (run xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s xs ih => exact ih (s.gate x)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel
