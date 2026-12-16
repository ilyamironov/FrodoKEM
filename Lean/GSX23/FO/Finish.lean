import FO.Average

/-!
# From pointwise game comparisons to an advantage bound

First integrate over the challenge message and external randomness oracle.
The nonsingleton-fiber loss is zero if the adversary makes no randomness
queries. For at least one query, the negative linear term of the sector
estimate absorbs this loss. Finally average over keys, using Cauchy–Schwarz
to bound the mean of the square roots of the spreadness probabilities.
-/

noncomputable section
open scoped Classical BigOperators
namespace FO
variable {K M R C : Type} [Fintype K] [Nonempty K]
  [Fintype M] [Nonempty M] [DecidableEq M] [Fintype R] [Nonempty R]

private lemma avg_error {I : Type} [Fintype I] {f g e : I → ℝ}
    (h : ∀ i, |f i - g i| ≤ e i) : |avg f - avg g| ≤ avg e :=
  (avg_abs_sub_le f g).trans (avg_mono h)

private lemma per_key (E : M → R → C) (D : C → Option M)
    (δ p : ℝ) (q n : ℕ) (L B : (M → R) → M → ℝ)
    (hδ : ∀ m, frac (fun r => D (E m r) ≠ some m) ≤ δ) (hδ0 : 0 ≤ δ)
    (hstep : ∀ g m, |L g m - B g m| ≤
      (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ))^2 + (n:ℝ)*(2*Real.sqrt (2*p)) +
      (if q ≠ 0 ∧ coll E g m then 1 else 0)) :
    |avg (fun g => avg (L g)) - avg (fun g => avg (B g))| ≤
    16 * (q:ℝ)^2 * δ + 2 * Real.sqrt 2 * (n:ℝ) * Real.sqrt p := by
  let a := (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ))^2 + (n:ℝ)*(2*Real.sqrt (2*p))
  let f (g : M → R) (m : M) : ℝ := if q ≠ 0 ∧ coll E g m then 1 else 0
  have hg (g : M → R) : |avg (L g) - avg (B g)| ≤ a + avg (f g) := by
    have h := avg_error (e := fun m => a + f g m) (hstep g)
    rwa [avg_add (fun _ : M => a) (f g), avg_const] at h
  apply (avg_error hg).trans
  rw [avg_add (fun _ : M → R => a) (fun g => avg (f g)), avg_const]
  unfold a
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  by_cases hq : q = 0
  · simp only [f, hq, ne_eq, not_true_eq_false, false_and, ite_false, avg_const, Nat.cast_zero]
    exact le_of_eq (by ring)
  · have hc : avg (fun g => avg (f g)) ≤ 2 * δ := by
      have h := collision_bound E D hδ
      apply le_trans _ h
      apply avg_mono
      intro g
      unfold frac
      apply avg_mono
      intro m
      by_cases hc : coll E g m <;> simp [f, hc, hq]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
    nlinarith only [hc, hδ0, mul_le_mul_of_nonneg_right hq' hδ0]

/-- The full constants, including the degenerate case of zero calls to G.
The spreadness parameter is supplied as a square to avoid real powers. -/
theorem finish (E : K → M → R → C) (D : K → C → Option M)
    (δ p : K → ℝ) (q n : ℕ) (L B : K → (M → R) → M → ℝ) {delta s : ℝ}
    (hδ : ∀ k m, frac (fun r => D k (E k m r) ≠ some m) ≤ δ k)
    (hδ0 : ∀ k, 0 ≤ δ k) (hp0 : ∀ k, 0 ≤ p k)
    (hstep : ∀ k g m, |L k g m - B k g m| ≤
      (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ k))^2 + (n:ℝ)*(2*Real.sqrt (2*p k)) +
      (if q ≠ 0 ∧ coll (E k) g m then 1 else 0))
    (hδ' : avg δ ≤ delta) (hp' : avg p ≤ s^2) (hs : 0 ≤ s) :
    |avg (fun k => avg (fun g => avg (L k g))) - 1/2| ≤
    |avg (fun k => avg (fun g => avg (B k g))) - 1/2| +
    16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s := by
  have h := avg_error (fun k => per_key (E k) (D k) (δ k) (p k) q n
    (L k) (B k) (hδ k) (hδ0 k) (hstep k))
  rw [avg_add (fun k => 16 * (q:ℝ)^2 * δ k)
      (fun k => 2 * Real.sqrt 2 * (n:ℝ) * Real.sqrt (p k)),
      avg_mul _ δ, avg_mul _ (fun k => Real.sqrt (p k))] at h
  have hroot := (avg_sqrt_le p hp0).trans (Real.sqrt_le_iff.mpr ⟨hs, hp'⟩)
  have h' := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hδ' (by positivity))
    (mul_le_mul_of_nonneg_left hroot (by positivity)))
  have ht := abs_sub_le (avg (fun k => avg (fun g => avg (L k g))))
    (avg (fun k => avg (fun g => avg (B k g)))) (1/2 : ℝ)
  linarith only [ht, h']

end FO
