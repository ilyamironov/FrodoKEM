import Selector.ForkGame
import EndToEnd

/-! Average the two simulation branches before bounding the error, then
average over setups. The selector is never conditioned on passing a screen
that could use private information. -/
namespace Frodo.Security.SeedOnly.Wire
open GHS5 Figure5MixtureSecurity SHAKEMatrix
open private GHS5.half_bits from Selector.ForkGame
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000

theorem combine_selected (r s y : Bool → ℝ) (Q d : ℕ) (ε T a j z : ℝ)
    (lo : 0 ≤ ε) (ht : 0 ≤ T) (nn : ∀ b, 0 ≤ y b)
    (hop : ∀ b, |r b-s b| ≤ failurePrice Q d (y b) ε T + j)
    (main : |s true-s false| ≤ 2*a+z) :
    |r true-r false| ≤ 2*(failurePrice Q d ((1/2:ℝ)*(y true + y false)) ε T + j + a)+z := by
  have both := selection_price_mean (flat Bool) Q d ε lo y (fun _ => T)
    nn (fun _ => ht) le_rfl (const_mean _ _).le
  rw [GHS5.half_bits,GHS5.half_bits] at both
  have h1 := abs_sub_le (r true) (s true) (r false)
  have h2 := abs_sub_le (s true) (s false) (r false)
  rw [abs_sub_comm (s false)] at h2
  linarith only [both,h1,h2,hop true, hop false, main]

theorem selected_price {I : Type} [Fintype I] (μ : PMF I) (y : I → ℝ)
    (Q d : ℕ) (δ ε T a : ℝ) (ok : I → Prop) [DecidablePred ok]
    (nn : ∀ i, 0 ≤ y i) (lo : 0 ≤ ε) (ht : 0 ≤ T)
    (avg : mean μ y ≤ δ) (nt : 0 ≤ a) :
    (mean μ fun i => if ok i then
      2 * (failurePrice Q d (y i) ε T + jointPrice ε Q d T + a) else 1) ≤
      (mean μ fun i => if ok i then 0 else 1) +
        2 * (failurePrice Q d δ ε T + jointPrice ε Q d T + a) := by
  have b := selection_price_mean μ Q d ε lo y (fun _ => T)
    nn (fun _ => ht) avg (const_mean μ T).le
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b le_rfl) le_rfl) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← const_mean μ a, ← const_mean μ (jointPrice ε Q d T), ←mean_add,
      ←mean_add, ←mean_scale, ←mean_add]
  apply mean_mono
  intro i _
  by_cases h : ok i
  · simp only [ite_eq_left h,zero_add,const_mean,le_refl]
  · simp only [ite_eq_right h]
    apply le_add_of_nonneg_right
    rw [jointPrice_eq]
    unfold failurePrice
    positivity

end
end Frodo.Security.SeedOnly.Wire
