import SecurityProofs.Quantum.RewindTransfer

/-! The one-pass monitor in the quantum CCA reduction.
The return pass starts on the unnormalized state that survived the
forward pass. Charging the two passes together gives a sharper bound. -/
namespace Frodo.Security.QuantumPuncture.Rewind
open private norm_run distance from SecurityProofs.Quantum.Puncture
open private cross phase_symm phase_expectation sum_sq survivor_plain from SecurityProofs.Quantum.Rewind
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]
set_option maxHeartbeats 900000

/-- The forward and return sums A and B contribute A² + 2AB.
The slack in the bound (5/3)(A² + B²) is ((2A − 3B)² + B²)/6. -/
theorem phase_five_thirds (b : Bool) (qs : List (Layer I)) (E : Finset I) (x : State I) :
    ‖inner (𝕜:=ℂ) (run b qs x) (phase E (run b qs x)) -
      inner (𝕜:=ℂ) (survivor qs x) (phase E (survivor qs x))‖ ≤
      (5/3) * qs.length * find (monitorLayers qs E) x := by
  let y := survivor qs x
  let e := run b qs x - y
  let A := ∑ j, Real.sqrt (firstHit qs x j)
  let B := ∑ j, Real.sqrt (firstHit (backward qs) (phase E y) j)
  have eA : ‖e‖ ≤ A := by
    rw [show e = run b qs x - survivor qs x from rfl, ←dist_eq_norm]
    exact distance ..
  have ee : ‖inner (𝕜:=ℂ) e (phase E e)‖ ≤ A^2 := by
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometryEquiv.norm_map, ←sq]
    exact pow_le_pow_left₀ (norm_nonneg _) eA 2
  have ey : ‖inner (𝕜:=ℂ) e (phase E y)‖ ≤ A * B := cross b qs x _
  have ye : ‖inner (𝕜:=ℂ) y (phase E e)‖ ≤ A * B := by
    rw [norm_inner_symm, LinearIsometryEquiv.inner_map_eq_flip, phase_symm]
    exact ey
  have decomp : inner (𝕜:=ℂ) (run b qs x) (phase E (run b qs x)) - inner (𝕜:=ℂ) y (phase E y) =
      inner (𝕜:=ℂ) e (phase E e) + (inner (𝕜:=ℂ) e (phase E y) + inner (𝕜:=ℂ) y (phase E e)) := by
    dsimp only [e]
    rw [map_sub]
    simp only [inner_sub_left,inner_sub_right]
    abel
  rw [decomp,find_rewind]
  refine (norm_add_le _ _).trans ((add_le_add ee ((norm_add_le _ _).trans
    (add_le_add ey ye))).trans ?_)
  have aa : A^2 ≤ qs.length * find qs x := sum_sq _ _
  have bb : B^2 ≤ qs.length * find (backward qs) (phase E y) := by
    simpa only [backward_length] using sum_sq (backward qs) (phase E y)
  change _ ≤ (5/3) * qs.length * (find qs x + find (backward qs) (phase E y))
  linarith only [aa, bb, sq_nonneg (2*A-3*B), sq_nonneg B]

/-- The two programmed circuits have a common reference monitor.
The left side is half the absolute difference in acceptance probabilities. -/
theorem common_reference_sharp (l r : List (Layer I)) (E : Finset I) (x : State I)
    (common : l.map referenceOnly = r.map referenceOnly) :
    |QROM.acceptMass E (run true l x) - QROM.acceptMass E (run true r x)| / 2 ≤
      (5/6) * l.length * find (monitorLayers (l.map referenceOnly) E) x := by
  have side (qs : List (Layer I)) := (Complex.abs_re_le_norm _).trans (phase_five_thirds true qs E x)
  simp only [Complex.sub_re,phase_expectation,norm_run] at side
  have hl := side l
  have hr := side r
  have len : l.length = r.length := by simpa using congrArg List.length common
  have mys : survivor l x = survivor r x := by rw [←survivor_plain l,common,survivor_plain]
  rw [←find_reference l, mys] at hl
  rw [←find_reference r, ←common, ←len] at hr
  have a := abs_le.mp hl
  have b := abs_le.mp hr
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {J M : Type} [Fintype J] [Fintype M] [Nonempty M]

/-- The signed one-pass test uses the actual message tape and subtracts
its score on a uniform independent tape. The per-probe cost parameter k
is twice the largest salt multiplicity in the FrodoKEM application. -/
theorem Trial.signed_once_sharp (a : Trial I J M) (q k : ℕ)
    (depth : a.probes.length ≤ q) (cost : budget a.probes ≤ q*k) :
    2 * a.gap ≤ (5/3) * q * (a.test id a.tape - a.dummy id) +
      (40/3) * (q:ℝ)^2 * k / Fintype.card M := by
  have bound : a.gap ≤ (5/6) * q * a.test id a.tape := by
    unfold Trial.gap Trial.test
    split
    next ok =>
      have h := common_reference_sharp a.left a.right a.E a.x
        ((a.left_match ok).trans (a.right_match ok).symm)
      rw [a.left_match ok] at h
      have len : a.left.length = a.probes.length := by
        simpa using congrArg List.length (a.left_match ok)
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (len.le.trans depth)) (by norm_num))
        (Finset.sum_nonneg fun _ _ => firstHit_nonneg ..))
    next => simp
  have dummy : a.dummy id ≤ 8 * ((q:ℝ) * k) / Fintype.card M := by
    have h := a.independent_test id 1 zero_le_one (fun _ _ _ => by simp)
    rw [one_mul] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast cost) (by norm_num)) (Nat.cast_nonneg _))
  calc
    _ ≤ (5/3) * q * a.test id a.tape := by linarith only [bound]
    _ ≤ (5/3) * q * (a.test id a.tape - a.dummy id +
          8 * ((q:ℝ) * k) / Fintype.card M) :=
      mul_le_mul_of_nonneg_left (by linarith only [dummy]) (by positivity)
    _ = _ := by ring

/-- Average the signed difference before taking any absolute value.
Here k is the maximum salt multiplicity, with mean at most τ, and each
probe has at most two candidates for each slot in its bucket. -/
theorem signed_average_sharp {T : Type} [Fintype T] (w : T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : T → Trial I J M) (q : ℕ) (k : T → ℕ) (τ : ℝ)
    (depth : ∀ i, (a i).probes.length ≤ q)
    (cost : ∀ i, budget (a i).probes ≤ q * (2 * k i))
    (mean : avg w (fun i => (k i : ℝ)) ≤ τ) :
    2 * avg w (fun i => (a i).gap) ≤
      (5/3) * q * avg w (fun i => (a i).test id (a i).tape - (a i).dummy id) +
      (80/3) * (q:ℝ)^2 * τ / Fintype.card M := by
  let D : T → ℝ := fun i => (a i).test id (a i).tape - (a i).dummy id
  let C : ℝ := (80/3) * (q:ℝ)^2 / Fintype.card M
  have step (i : T) : 2 * (a i).gap ≤ (5/3) * q * D i + C * k i := by
    apply ((a i).signed_once_sharp q (2 * k i) (depth i) (cost i)).trans_eq
    unfold C D
    push_cast
    ring
  calc
    _ ≤ (5/3) * q * avg w D + C * avg w (fun i => (k i : ℝ)) := by
      simp only [avg, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        simpa only [mul_add, mul_left_comm (w i)] using
          mul_le_mul_of_nonneg_left (step i) (hw i)
    _ ≤ (5/3) * q * avg w D + C * τ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left mean (by unfold C; positivity))
    _ = _ := by unfold C D; ring

end
end Frodo.Security.QuantumPuncture.Rewind
