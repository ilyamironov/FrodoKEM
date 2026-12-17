import SignedCPA

/-! The same public PKE test across the complete setup distribution.
    Each mode retains its own running time. The outer law may include
    arbitrary secrets as long as the supplied view and encryption
    function are the ones in the claimed public-key experiment. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Signed
open Frodo Figure5MixtureSecurity SHAKEMatrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {I J M H S R W C PK Θ : Type} [Fintype I] [Fintype J] [Fintype M] [Nonempty M]
    [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] [Fintype W] [Nonempty W]

def delta (ct : (J → M) → (J → R) → J → C) (P : Test J M S W C) (mode : Public.Mode) :=
  Hybrid.win (branch ct P mode true) - Hybrid.win (branch ct P mode false)


theorem delta_congr {ct ct' : (J → M) → (J → R) → J → C}
    (P : Test J M S W C) (mode : Public.Mode) (same : ∀ m r, ct m r = ct' m r) :
    delta ct P mode = delta ct' P mode := by
  rw [show ct = ct' by exact funext fun m => funext (same m)]

theorem delta_zero (ct : (J → M) → (J → R) → J → C) (mode : Public.Mode) :
    delta ct (fun (_ : J → S) (_ : W) _ _ _ => PMF.pure false) mode = 0 := by
  simp only [delta,branch,PMF.bind_const,sub_self]

section Local
variable {msg : H → J → M} {q : ℕ}
    (c : ∀ (s : J → S) (_ : W) (_ : J → C),
      Control.Compiled I J M H msg q (2 * occupancy (fun _ : J => ()) s))
    (left right : (J → M) → (J → R) → H) (ct : (J → M) → (J → R) → J → C)
    (l : ∀ m r, msg (left m r) = m) (rgt : ∀ m r, msg (right m r) = m)
    (L : ℕ) (hL : 1 ≤ L) (size : 2*q ≤ L^2)

theorem avgGap_nonneg : 0 ≤ avgGap c left right ct := by
  unfold avgGap
  have h := mean_mono (flat (J → M)) (fun m _ =>
    mean_mono (flat (J → S)) (fun s _ =>
      mean_mono (flat (J → R)) (fun r _ =>
        mean_mono (flat W) (fun w _ =>
          gap_nonneg (c s w (ct m r)) (left m r) (right m r)))))
  simpa only [const_mean] using h

include l rgt size in
theorem delta_rates :
    2 * avgGap c left right ct ≤ min
      (2*q*delta ct (testOf c) .once + 32*(q:ℝ)^2*Public.tau J S / Fintype.card M)
      (4*delta ct (testOf c) (.amplified L hL) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau J S / Fintype.card M) := by
  simpa only [avgTest_eq,delta] using rates c left right ct l rgt L hL size

include l size in
theorem rates_nonneg :
    0 ≤ min
      (2*q*delta ct (testOf c) .once + 32*(q:ℝ)^2*Public.tau J S / Fintype.card M)
      (4*delta ct (testOf c) (.amplified L hL) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau J S / Fintype.card M) :=
  (mul_nonneg (by norm_num) (avgGap_nonneg c left left ct)).trans
    (delta_rates c left left ct l l L hL size)

end Local

variable [Fintype Θ] [Fintype PK] (μ : PMF Θ) (view : Θ → J → PK)
    (enc : Public.Encrypt PK M R C) (test : (J → PK) → Test J M S W C)
    (src : Θ → Bool → ℝ) (e : Θ → ℝ)

private theorem outer (mode : Public.Mode) (a b : ℝ) (ha : 0 ≤ a)
    (step : ∀ θ, μ θ ≠ 0 → |src θ true - src θ false| ≤ e θ +
      (a * delta (Public.ciphertexts enc (view θ)) (test (view θ)) mode + b)) :
    |mean μ (fun θ => src θ true) - mean μ (fun θ => src θ false)| ≤ mean μ e +
      (a * (2 * Public.advantage (μ.map view) enc (adversary test mode)) + b) := by
  apply (mean_abs_diff ..).trans
  apply (mean_mono μ step).trans
  rw [mean_add,mean_add,mean_scale,const_mean]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (cpa μ view enc test mode) ha) le_rfl)

theorem reduction (q L : ℕ) (hL : 1 ≤ L)
    (step : ∀ θ, μ θ ≠ 0 → |src θ true - src θ false| ≤ e θ + min
      (2*q*delta (Public.ciphertexts enc (view θ)) (test (view θ)) .once +
        32*(q:ℝ)^2*Public.tau J S / Fintype.card M)
      (4*delta (Public.ciphertexts enc (view θ)) (test (view θ)) (.amplified L hL) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau J S / Fintype.card M)) :
    |mean μ (fun θ => src θ true) - mean μ (fun θ => src θ false)| ≤ mean μ e + min
      (2*q*(2 * Public.advantage (μ.map view) enc (adversary test .once)) +
        32*(q:ℝ)^2*Public.tau J S / Fintype.card M)
      (4*(2 * Public.advantage (μ.map view) enc (adversary test (.amplified L hL))) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau J S / Fintype.card M) := by
  rw [add_min]
  exact le_min
    (outer μ view enc test src e .once _ _ (by positivity) (fun θ h =>
      (step θ h).trans (add_le_add le_rfl (min_le_left _ _))))
    (outer μ view enc test src e (.amplified L hL) _ _ (by norm_num) (fun θ h =>
      (step θ h).trans (add_le_add le_rfl (min_le_right _ _))))

end
end Frodo.Security.QuantumPuncture.Rewind.Signed
