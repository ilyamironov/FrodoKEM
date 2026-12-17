import SecurityProofs.Quantum.GHS5.FailureMean

/-! Average the exact decapsulation comparison over any joint setup.
The only fresh randomness in the inner mean is the salt tape. On a
screened setup, charge its probability once and set its failure rate to
zero in the expectation used by the two good branches. -/
namespace Frodo.Security.SeedOnly.Wire
open GHS5 Figure5MixtureSecurity SHAKEMatrix
open private GHS5.mean_root_square GHS5.salt_mean from SecurityProofs.Quantum.GHS5.FailureMean
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000

variable {Θ : Type} [Fintype Θ] (μ : PMF Θ) (rate : Θ → ℝ)
  (Q d : ℕ) (δ ε : ℝ) (u c : ℕ) (S : Type) [Fintype S] [Nonempty S]

theorem average_decap (nn : ∀ θ, 0 ≤ rate θ) (lo : 0 ≤ ε) (avg : mean μ rate ≤ δ) :
    (mean μ fun θ => mean (flat (Slot u c → S)) fun s =>
      failurePrice Q d (rate θ) ε (peak s) + jointPrice ε Q d (peak s)) ≤
      failurePrice Q d δ ε (tau u c S) + jointPrice ε Q d (tau u c S) := by
  have f : mean μ (fun θ => failurePrice Q d (rate θ) ε (tau u c S)) ≤
      failurePrice Q d δ ε (tau u c S) := by
    unfold failurePrice
    simp only [← mul_assoc]
    exact GHS5.mean_root_square μ rate δ _ _ nn avg (by positivity) (by positivity)
  apply le_trans _ (add_le_add f le_rfl)
  rw [← const_mean μ (jointPrice ε Q d (tau u c S)),← mean_add]
  apply mean_mono
  intro θ _
  rw [mean_add]
  exact add_le_add (GHS5.salt_mean Q d (rate θ) ε lo) (average_jointPrice ε Q d)

theorem screened_decap (good : Θ → Prop) [DecidablePred good] (t : ℝ)
    (nn : ∀ θ, good θ → 0 ≤ rate θ) (lo : 0 ≤ ε)
    (avg : (mean μ fun θ => if good θ then rate θ else 0) ≤ δ) (nt : 0 ≤ t) :
    (mean μ fun θ => if good θ then
      2 * ((mean (flat (Slot u c → S)) fun s =>
        failurePrice Q d (rate θ) ε (peak s) + jointPrice ε Q d (peak s)) + t)
      else 1) ≤
      (mean μ fun θ => if good θ then 0 else 1) +
        2 * (failurePrice Q d δ ε (tau u c S) + jointPrice ε Q d (tau u c S) + t) := by
  let rate' θ := if good θ then rate θ else 0
  have nn' (θ : Θ) : 0 ≤ rate' θ := by
    unfold rate'
    split
    · exact nn θ ‹_›
    · exact le_rfl
  have b := average_decap μ rate' Q d δ ε u c S nn' lo avg
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add b le_rfl) (by norm_num : (0:ℝ) ≤ 2)))
  rw [←const_mean μ t, ←mean_add, ←mean_scale, ←mean_add]
  apply mean_mono
  intro θ _
  by_cases h : good θ
  · simp only [rate',ite_eq_left h,zero_add,const_mean,le_refl]
  · simp only [rate',ite_eq_right h]
    apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    apply add_nonneg _ nt
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg ENNReal.toReal_nonneg
    dsimp only
    rw [jointPrice_eq]
    unfold failurePrice
    positivity

private def canonical (i j : ℕ) (A : Type) [Fintype A] : Fintype (Slot i j → A) := inferInstance

/-- Permit the function-space enumeration used internally in priceMean. -/
theorem screened_decap_enum (enum : Fintype (Slot u c → S))
    (good : Θ → Prop) [DecidablePred good] (t : ℝ)
    (nn : ∀ θ, good θ → 0 ≤ rate θ) (lo : 0 ≤ ε)
    (avg : (mean μ fun θ => if good θ then rate θ else 0) ≤ δ) (nt : 0 ≤ t) :
    (mean μ fun θ => if good θ then
      2 * ((@mean _ enum (@flat _ enum _) fun s =>
        failurePrice Q d (rate θ) ε (peak s) + jointPrice ε Q d (peak s)) + t)
      else 1) ≤
      (mean μ fun θ => if good θ then 0 else 1) +
        2 * (failurePrice Q d δ ε (tau u c S) + jointPrice ε Q d (tau u c S) + t) := by
  rw [Subsingleton.elim enum (canonical u c S)]
  unfold canonical
  exact screened_decap μ rate Q d δ ε u c S good t nn lo avg nt

end
end Frodo.Security.SeedOnly.Wire
