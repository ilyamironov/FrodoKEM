import FO.Base

/-!
# The reflection of one database cell

All coordinates are real. Splitting the reflection vector at the support of a
test gives two orthogonal terms in the commutator. We bound their *squared*
lengths separately; taking a triangle inequality here would lose a factor.
-/

noncomputable section
open scoped BigOperators Classical
namespace FO

variable {R I : Type} [Fintype R] [Nonempty R] [Fintype I]

lemma mass_tilt : mass (tilt (R := R)) = 2 := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := by positivity
  rw [mass, Fintype.sum_option]
  simp only [tilt, one_pow, neg_sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  norm_num

omit [Nonempty R] in
lemma mass_cut_tilt (p : Option R → Prop) (hp : ¬p none) :
    mass (cut p tilt) = frac (fun r => p (some r)) := by
  rw [mass, Fintype.sum_option, frac, avg, div_eq_mul_inv, Finset.sum_mul]
  simp only [cut, ite_eq_right hp, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p (some i) <;>
    simp [hi, tilt, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private def innerCell (u v : Vec I) : ℝ := ∑ i, u i * v i

private lemma dot_reflectCell (u : Vec (Option R)) :
    innerCell tilt (reflectCell u) = -innerCell tilt u := by
  let a := innerCell tilt u
  calc
    _ = ∑ i, (tilt i * u i - (tilt i)^2 * a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold reflectCell
      change tilt i * (u i - tilt i * a) = _
      ring
    _ = a - mass (tilt (R := R)) * a := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    _ = _ := by rw [mass_tilt]; change a - 2 * a = -a; ring

lemma reflectCell_twice (u : Vec (Option R)) : reflectCell (reflectCell u) = u := by
  funext i
  change reflectCell u i - tilt i * innerCell tilt (reflectCell u) = _
  rw [dot_reflectCell]
  change u i - tilt i * innerCell tilt u - _ = _
  ring

lemma reflectCell_iso : Iso (reflectCell (R := R)) := by
  constructor
  · intro u v
    funext i
    simp only [reflectCell, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  · intro u
    let a := innerCell tilt u
    calc
      _ = ∑ i, ((u i)^2 - (tilt i * u i) * (2 * a) + (tilt i)^2 * a^2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (u i - tilt i * a)^2 = _
        ring
      _ = mass u - a * (2 * a) + mass (tilt (R := R)) * a^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rfl
      _ = _ := by rw [mass_tilt]; ring

private lemma split_mass (p : I → Prop) (u : Vec I) :
    mass (cut p u) + mass (cut (fun i => ¬p i) u) = mass u := by
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [cut, hi]

private lemma split_dot (p : I → Prop) (v u : Vec I) :
    innerCell v u = innerCell v (cut p u) + innerCell v (cut (fun i => ¬p i) u) := by
  simp only [innerCell, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [cut, hi]

private lemma cs_cut (p : I → Prop) (v u : Vec I) :
    (innerCell v (cut p u))^2 ≤ mass (cut p v) * mass (cut p u) := by
  have he : innerCell v (cut p u) = innerCell (cut p v) (cut p u) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p i <;> simp [cut, hi]
  rw [he]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [Nonempty R] in
private lemma mass_comm (p : Option R → Prop) (u : Vec (Option R)) :
    mass (cut p (reflectCell u) - reflectCell (cut p u)) =
    mass (cut p tilt) * (innerCell tilt (cut (fun i => ¬p i) u))^2 +
    mass (cut (fun i => ¬p i) tilt) * (innerCell tilt (cut p u))^2 := by
  simp only [mass, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (cut p (reflectCell u) i -
    (cut p u i - tilt i * innerCell tilt (cut p u)))^2 = _
  by_cases hi : p i
  · rw [show cut p (reflectCell u) i = u i - tilt i * innerCell tilt u from ite_eq_left hi,
       split_dot p tilt u]
    simp only [show cut p u i = u i from ite_eq_left hi,
      show cut p tilt i = tilt i from ite_eq_left hi,
      show cut (fun i => ¬p i) tilt i = 0 from ite_eq_right (not_not.mpr hi)]
    ring
  · simp only [show cut p (reflectCell u) i = 0 from ite_eq_right hi,
      show cut p u i = 0 from ite_eq_right hi,
      show cut p tilt i = 0 from ite_eq_right hi,
      show cut (fun i => ¬p i) tilt i = tilt i from ite_eq_left hi]
    ring

lemma reflectCell_comm (p : Option R → Prop) (hp : ¬p none) (u : Vec (Option R)) :
    mass (cut p (reflectCell u) - reflectCell (cut p u)) ≤
    2 * frac (fun r => p (some r)) * mass u := by
  let q := fun i => ¬p i
  have hv : 0 ≤ mass (cut p tilt) := by unfold mass; positivity
  have hw : 0 ≤ mass (cut q tilt) := by unfold mass; positivity
  have hu : 0 ≤ mass u := by unfold mass; positivity
  have hw' : mass (cut q tilt) ≤ 2 := by
    have h := split_mass p tilt
    rw [mass_tilt] at h
    exact le_trans (le_add_of_nonneg_left hv) (le_of_eq h)
  rw [mass_comm, ← mass_cut_tilt p hp]
  calc
    _ ≤ mass (cut p tilt) * (mass (cut q tilt) * mass (cut q u)) +
        mass (cut q tilt) * (mass (cut p tilt) * mass (cut p u)) :=
      add_le_add (mul_le_mul_of_nonneg_left (cs_cut q tilt u) hv)
        (mul_le_mul_of_nonneg_left (cs_cut p tilt u) hw)
    _ = mass (cut q tilt) * mass (cut p tilt) * (mass (cut p u) + mass (cut q u)) := by ring
    _ ≤ _ := by
      rw [show mass (cut p u) + mass (cut q u) = mass u from split_mass p u]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw' hv) hu

end FO
