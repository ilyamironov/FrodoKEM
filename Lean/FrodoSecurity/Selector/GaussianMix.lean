import Selector.GaussianLaw
import Selector.Column

/-! # The random translation used by the Gaussian column test

The translation sampler has an all-coordinate branch and 2N branches
modifying just one coordinate. Its law is independent of the input. -/
namespace Frodo.Security.Gaussian
open Finset GHS25.Selector.Shift GHS25.Selector.Shift.Law
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {N : ℕ} {K : (Fin N → ℤ) → ℝ} {ψ : ℤ → ℝ}

theorem prod_total (hp : ∀ k, 0 ≤ ψ k) (hs : HasSum ψ 1) (N : ℕ) :
    HasSum (fun x : Fin N → ℤ => ∏ i, ψ (x i)) 1 := by
  have hn : ∀ x : Fin N → ℤ, 0 ≤ ∏ i, ψ (x i) :=
    fun _ => prod_nonneg fun _ _ => hp _
  have h : Summable (fun x : Fin N → ℤ => ∏ i, ψ (x i)) := by
    simpa only [one_mul] using summable_prob (K:=fun _ : Fin N → ℤ => (1:ℝ))
      (fun _ => zero_le_one) (fun _ => le_rfl) hp hs.summable
  convert! h.hasSum using 1
  symm
  apply le_antisymm
  · apply h.tsum_le_of_sum_le
    intro t
    let s := t.biUnion fun x => univ.image x
    have sub : t ⊆ Fintype.piFinset (fun _ : Fin N => s) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun i =>
        mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => hn x).trans ?_
    rw [← sum_pow']
    exact pow_le_one₀ (sum_nonneg fun i _ => hp i)
      ((hs.summable.sum_le_tsum s fun i _ => hp i).trans_eq hs.tsum_eq)
  · have t : Filter.Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ψ i) Filter.atTop (nhds 1) := hs
    have l := t.pow N
    rw [one_pow] at l
    apply le_of_tendsto' l
    intro s
    rw [sum_pow']
    exact h.sum_le_tsum _ fun x _ => hn x

def mix (j : ℕ) (d : ℤ) (h : ℝ) (f : (Fin N → ℤ) → ℝ) : ℝ :=
  (1-2*N*h) * (∑ a : Fin N → Fin 5, (∏ i, weight j (a i)) * f (fun i => digit (a i))) +
  h * ∑ i, (f (singleShift i d) + f (singleShift i (-d)))

theorem mix_const (N : ℕ) {j : ℕ} (hj : j < 10) (d : ℤ) (h c : ℝ) :
    mix (N:=N) j d h (fun _ => c) = c := by
  unfold mix
  rw [← sum_mul, ← Fintype.prod_sum (fun (_ : Fin N) t => weight j t)]
  simp only [weight_sum j hj, prod_const_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mix_mono (j : ℕ) (d : ℤ) {h : ℝ} (hn : 2*N*h ≤ 1) (hh : 0 ≤ h)
    {f g : (Fin N → ℤ) → ℝ} (hle : ∀ x, f x ≤ g x) : mix j d h f ≤ mix j d h g :=
  add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (hle _) (prod_nonneg fun _ _ => weight_nc _ _)) (sub_nonneg.mpr hn))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => add_le_add (hle _) (hle _)) hh)

private theorem avg_add' {X : Type} [Fintype X] (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem mix_avg {X : Type} [Fintype X] (j : ℕ) (d : ℤ) (h : ℝ) (μ : Law X)
    (f : X → (Fin N → ℤ) → ℝ) :
    μ.avg (fun x => mix j d h (f x)) = mix j d h (fun v => μ.avg (fun x => f x v)) := by
  simp only [mix, avg_add', avg_sum, ← mul_avg]

theorem mix_prob (hk : ∀ x, 0 ≤ K x) (hk1 : ∀ x, K x ≤ 1)
    (hp : ∀ k, 0 ≤ ψ k) (hs : Summable ψ) (j : ℕ) (d : ℤ) (h : ℝ) :
    prob N (fun x => mix j d h (fun v => K (x + v))) ψ =
      (1-2*N*h) * prob N K (shifted ψ j true) + h * shiftSum N K ψ d := by
  rw [shifted_eq hk hk1 hp hs, shiftSum_eq hk hk1 hp hs]
  have mv (v : Fin N → ℤ) : HasSum (fun x => K (x + v) * ∏ i, ψ (x i)) (moved N K ψ v) :=
    (summable_prob (K:=fun x => K (x+v)) (fun _ => hk _) (fun _ => hk1 _) hp hs).hasSum
  have all := (hasSum_sum (s:=univ) (fun (a : Fin N → Fin 5) _ =>
    (mv (fun i => digit (a i))).mul_left (∏ i, weight j (a i)))).mul_left (1-2*N*h)
  have one := (hasSum_sum (s:=univ) (fun i _ =>
    (mv (singleShift i d)).add (mv (singleShift i (-d))))).mul_left h
  refine Eq.trans ?_ (all.add one).tsum_eq
  apply tsum_congr
  intro x
  simp only [mix, add_mul, mul_assoc, sum_mul]

end
end Frodo.Security.Gaussian
