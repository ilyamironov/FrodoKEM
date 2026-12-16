import FO.Cell

/-!
# Controlled reflections

The workspace coordinate chooses either an address or a no-operation.
Replacing a single label at that address and retaining its old value gives
a bijection. This lets us sum the one-cell bounds without any factor for the
number of addresses or workspace dimension.
-/

noncomputable section
open scoped BigOperators Classical
namespace FO

variable {M R W : Type} [DecidableEq M]

private def sectionAt (x : M) (d : DB M R) (w : W) (u : St M R W) : Vec (Option R) :=
  fun r => u (Function.update d x r,w)

private lemma sectionAt_sub (x : M) (d : DB M R) (w : W) (u v : St M R W) :
    sectionAt x d w (u - v) = sectionAt x d w u - sectionAt x d w v := rfl

private lemma sectionAt_cut (x : M) (d : DB M R) (w : W) (p : DB M R × W → Prop)
    (u : St M R W) :
    sectionAt x d w (cut p u) =
      cut (fun r => p (Function.update d x r,w)) (sectionAt x d w u) := rfl

variable [Fintype R]

private lemma sectionAt_rot (x : M) (d : DB M R) (w : W) (a : W → Option M)
    (h : a w = some x) (u : St M R W) :
    sectionAt x d w (rot a u) = reflectCell (sectionAt x d w u) := by
  funext r
  simp only [sectionAt, rot, h, Function.update_self, Function.update_idem]
  rfl

lemma rot_twice [Nonempty R] (a : W → Option M) (u : St M R W) :
    rot a (rot a u) = u := by
  funext ⟨d,w⟩
  cases hw : a w with
  | none => simp only [rot, hw]
  | some x =>
    have hs := sectionAt_rot x d w a hw (rot a u)
    rw [sectionAt_rot x d w a hw u, reflectCell_twice] at hs
    simpa only [sectionAt, Function.update_eq_self] using congrFun hs (d x)

variable [Fintype M]

private lemma sum_sections (x : M) (w : W) (u : St M R W) :
    ∑ d, mass (sectionAt x d w u) =
      (Fintype.card (Option R) : ℝ) * ∑ d, (u (d,w))^2 := by
  let s := fun z : DB M R × Option R => (Function.update z.1 x z.2, z.1 x)
  have hi : Function.Involutive s := by
    rintro ⟨d,r⟩
    simp only [s, Function.update_idem, Function.update_self, Function.update_eq_self]
  have h := Equiv.sum_comp (Function.Involutive.toPerm s hi) (fun z => (u (z.1,w))^2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (fun z : DB M R × Option R => (u (z.1,w))^2)] at h
  simp only [
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

variable [Fintype W]

private lemma section_bound (a : W → Option M) (u v : St M R W) (k : ℝ)
    (idle : ∀ d w, a w = none → (v (d,w))^2 ≤ k * (u (d,w))^2)
    (act : ∀ d w x, a w = some x →
      mass (sectionAt x d w v) ≤ k * mass (sectionAt x d w u)) :
    mass v ≤ k * mass u := by
  rw [mass, mass, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  cases hw : a w with
  | none =>
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => idle d w hw
  | some x =>
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Option R) : ℝ) by positivity)
    rw [mul_left_comm _ k, ← sum_sections x w v, ← sum_sections x w u, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => act d w x hw

lemma rot_iso [Nonempty R] (a : W → Option M) : Iso (rot (R := R) a) := by
  constructor
  · intro u v
    funext ⟨d,w⟩
    cases hw : a w with
    | none => simp only [rot, hw, Pi.sub_apply]
    | some x =>
      have h := reflectCell_iso.1 (sectionAt x d w u) (sectionAt x d w v)
      simpa only [rot, hw, sectionAt, Pi.sub_apply] using! congrFun h (d x)
  · intro u
    have hbound : ∀ z : St M R W, mass (rot a z) ≤ mass z := by
      intro z
      rw [← one_mul (mass z)]
      refine section_bound a z (rot a z) 1 ?_ ?_
      · intro d w hw
        simp [rot, hw]
      · intro d w x hw
        rw [sectionAt_rot x d w a hw, reflectCell_iso.2, one_mul]
    exact le_antisymm (hbound u) (by simpa only [rot_twice] using hbound (rot a u))

lemma rot_comm [Nonempty R] (a : W → Option M) (p : DB M R × W → Prop)
    {e : ℝ} (he : 0 ≤ e)
    (h : ∀ d w x, a w = some x →
      ((∀ r : Option R, p (Function.update d x r,w)) ∨
       (¬p (Function.update d x none,w) ∧
         frac (fun r : R => p (Function.update d x (some r),w)) ≤ e)))
    (u : St M R W) :
    mass (cut p (rot a u) - rot a (cut p u)) ≤ 2 * e * mass u := by
  refine section_bound a u _ _ ?_ ?_
  · intro d w hw
    simp only [Pi.sub_apply, cut, rot, hw, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · intro d w x hw
    rw [sectionAt_sub, sectionAt_cut, sectionAt_rot x d w a hw,
        sectionAt_rot x d w a hw, sectionAt_cut]
    let t := fun r => p (Function.update d x r, w)
    have hm : 0 ≤ mass (sectionAt x d w u) := by unfold mass; positivity
    rcases h d w x hw with hall | ⟨hn,hf⟩
    · have hid : ∀ z, cut t z = z := by intro z; funext r; exact ite_eq_left (hall r)
      rw [hid, hid, sub_self]
      simpa [mass] using (show 0 ≤ 2 * e * mass (sectionAt x d w u) by positivity)
    · exact (reflectCell_comm t hn (sectionAt x d w u)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hm)

end FO
