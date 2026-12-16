import FO.Base

noncomputable section
open scoped Classical
namespace FO
variable {I : Type} [Fintype I]

lemma mass_nonneg (u : Vec I) : 0 ≤ mass u := by unfold mass; positivity
lemma mag_nonneg (u : Vec I) : 0 ≤ mag u := Real.sqrt_nonneg _
lemma mag_sq (u : Vec I) : mag u ^ 2 = mass u := Real.sq_sqrt (mass_nonneg _)
lemma mag_zero : mag (0 : Vec I) = 0 := by simp [mag, mass]
lemma Iso.mag_eq {A : Vec I → Vec I} (h : Iso A) (u : Vec I) : mag (A u) = mag u := by
  rw [mag, h.2, mag]
lemma mag_cut_le (p : I → Prop) (u : Vec I) : mag (cut p u) ≤ mag u := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  by_cases h : p i <;> simp [cut, h, sq_nonneg]
lemma mag_sub_comm (u v : Vec I) : mag (u - v) = mag (v - u) := by
  unfold mag mass
  simp only [Pi.sub_apply, ← neg_sub (u _) (v _), neg_sq]
lemma mag_add_le (u v : Vec I) : mag (u + v) ≤ mag u + mag v := by
  have h : (∑ i, u i * v i)^2 ≤ mass u * mass v :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← mag_sq, ← mag_sq, ← mul_pow] at h
  have ht := mul_nonneg (mag_nonneg u) (mag_nonneg v)
  have hcs : ∑ i, u i * v i ≤ mag u * mag v := by nlinarith
  have he : mass (u + v) = mass u + mass v + 2 * ∑ i, u i * v i := by
    simp only [mass, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith [mag_sq u, mag_sq v, mag_sq (u + v), mag_nonneg u, mag_nonneg v]
lemma mag_triangle (u v w : Vec I) : mag (u - w) ≤ mag (u - v) + mag (v - w) := by
  simpa using mag_add_le (u-v) (v-w)
lemma Iso.comp {A B : Vec I → Vec I} (hA : Iso A) (hB : Iso B) : Iso (A ∘ B) :=
  ⟨fun u v => by simp only [Function.comp_apply, hA.1, hB.1],
   fun u => by simp only [Function.comp_apply, hA.2, hB.2]⟩
lemma Iso.dist {A : Vec I → Vec I} (hA : Iso A) (u v : Vec I) :
    mag (A u - A v) = mag (u-v) := by rw [← hA.1, hA.mag_eq]
lemma mag_bound {u v : Vec I} {e : ℝ} (h : mass u ≤ e * mass v) :
    mag u ≤ Real.sqrt e * mag v := by
  by_cases he : 0 ≤ e
  · rw [mag, mag, ← Real.sqrt_mul he]; exact Real.sqrt_le_sqrt h
  · have hu := LE.le.trans h (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (mass_nonneg v))
    rw [mag, Real.sqrt_eq_zero_of_nonpos hu]; exact mul_nonneg (Real.sqrt_nonneg _) (mag_nonneg _)
end FO
