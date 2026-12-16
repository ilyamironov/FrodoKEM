import FO.Tree

/-!
# Centered measurements on unnormalized branches

Keeping the total mass of the two states as a variable allows branch
probabilities to disagree. Cauchy–Schwarz recombines the two children of a
measurement without a factor for the number of possible measurement outcomes.
-/
noncomputable section
open scoped Classical BigOperators
namespace FO
variable {I : Type} [Fintype I]

def meanMass (u v : Vec I) : ℝ := (mass u + mass v) / 2

lemma meanMass_nonneg (u v : Vec I) : 0 ≤ meanMass u v :=
  div_nonneg (add_nonneg (mass_nonneg u) (mass_nonneg v)) (by norm_num)

lemma mass_split (p : I → Prop) (u : Vec I) :
    mass (cut p u) + mass (cut (fun i => ¬p i) u) = mass u := by
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [cut, hi]

lemma meanMass_split (p : I → Prop) (u v : Vec I) :
    meanMass (cut p u) (cut p v) +
      meanMass (cut (fun i => ¬p i) u) (cut (fun i => ¬p i) v) = meanMass u v := by
  unfold meanMass
  rw [← add_div, add_add_add_comm, mass_split p u, mass_split p v]

lemma sqrt_cs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt b + Real.sqrt c * Real.sqrt d ≤
    Real.sqrt (a+c) * Real.sqrt (b+d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hc), Real.sq_sqrt (add_nonneg hb hd)]
  have h : ∀ x y z w : ℝ, (x*y + z*w)^2 ≤ (x^2 + z^2)*(y^2 + w^2) := by
    intros x y z w
    nlinarith only [sq_nonneg (x*w - z*y)]
  simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd] using
    h (Real.sqrt a) (Real.sqrt b) (Real.sqrt c) (Real.sqrt d)

lemma terminal_diff (win : I → Prop) (u v : Vec I) :
    |(mass (cut win u) - mass u/2) - (mass (cut win v) - mass v/2)| ≤
      mag (u-v) * Real.sqrt (meanMass u v) := by
  let g : Vec I := fun i => if win i then (u i + v i)/2 else -(u i + v i)/2
  have hg : mass g ≤ meanMass u v := by
    unfold meanMass mass
    rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp [g]
    split <;> nlinarith [sq_nonneg (u i - v i)]
  have hsum : (mass (cut win u) - mass u/2) - (mass (cut win v) - mass v/2) =
      ∑ i, (u - v) i * g i := by
    unfold mass
    simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : win i <;> simp [cut, g, h] <;> ring
  rw [hsum]
  apply le_of_sq_le_sq _ (mul_nonneg (mag_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, mag_sq, Real.sq_sqrt (meanMass_nonneg _ _)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u-v) g).trans
    (mul_le_mul_of_nonneg_left hg (mass_nonneg _))

private lemma half_bound (win : I → Prop) (u : Vec I) :
    |mass (cut win u) - mass u/2| ≤ mass u/2 := by
  have hm := mass_nonneg (cut win u)
  have hc := mass_nonneg (cut (fun i => ¬win i) u)
  have he := mass_split win u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma terminal_sector (p win : I → Prop) (u v : Vec I) :
    |(mass (cut win u) - mass u/2) - (mass (cut win v) - mass v/2)| ≤
      mag (cut (fun i => ¬p i) (u-v)) * Real.sqrt (meanMass u v) +
        meanMass (cut p u) (cut p v) := by
  let q := fun i => ¬p i
  let S := fun z => mass (cut win z) - mass z/2
  have hs (z : Vec I) : S z = S (cut q z) + S (cut p z) := by
    have hc (t : I → Prop) : cut win (cut t z) = cut t (cut win z) := by
      funext i
      by_cases h : win i <;> by_cases g : t i <;> simp [cut, h, g]
    unfold S
    rw [hc q, hc p]
    unfold q
    linarith only [mass_split p z, mass_split p (cut win z)]
  have hc : cut q u - cut q v = cut q (u-v) := by
    funext i
    by_cases hi : q i <;> simp [cut, hi]
  have hmean : meanMass (cut q u) (cut q v) ≤ meanMass u v := by
    exact (le_add_of_nonneg_left (meanMass_nonneg (cut p u) (cut p v))).trans_eq
      (meanMass_split p u v)
  change |S u - S v| ≤ _
  rw [hs u, hs v, add_sub_add_comm]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · refine (terminal_diff win (cut q u) (cut q v)).trans ?_
    rw [hc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmean) (mag_nonneg _)
  · rw [meanMass, add_div]
    exact (abs_sub _ _).trans (add_le_add (half_bound win (cut p u)) (half_bound win (cut p v)))

end FO
