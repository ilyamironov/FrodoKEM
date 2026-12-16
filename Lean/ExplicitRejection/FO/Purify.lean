import FO.Cell

/-!
# Purifying a uniform private random function

A column of the table encoding is the tensor product, over addresses,
of reflected nonblank basis vectors. The columns are orthonormal. This
file proves the normalization, marginal and one-cell decompression
identities used to change basis inside a game.
-/

noncomputable section
open scoped BigOperators Classical
namespace FO

variable {M R W : Type} [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

def kernel (r : R) (v : Option R) : ℝ :=
  (if v = some r then 1 else 0) - tilt v * tilt (some r)

def encode (t : M → R) (d : DB M R) : ℝ :=
  ∏ x, kernel (t x) (d x)

def eraseKernel (t : M → R) (d : DB M R) (x : M) : ℝ :=
  ∏ y ∈ Finset.univ.erase x, kernel (t y) (d y)

def pureTable (u : (M → R) → Vec W) : St M R W :=
  fun ⟨d,w⟩ => (Real.sqrt (Fintype.card (M → R)))⁻¹ * ∑ t, encode t d * u t w


omit [Nonempty R] in
private lemma kernel_reflect (r : R) :
    kernel r = reflectCell (fun v => if v = some r then 1 else 0) := by
  funext v
  simp [kernel, reflectCell, mul_ite]

private lemma reflect_kernel (r : R) (v : Option R) :
    reflectCell (kernel r) v = if v = some r then 1 else 0 := by
  rw [kernel_reflect, reflectCell_twice]

private lemma kernel_orthog (s t : R) :
    ∑ v, kernel s v * kernel t v = if s = t then 1 else 0 := by
  calc
    _ = ∑ v : Option R, ((if v = some s then kernel t v else 0) -
        tilt (some s) * (tilt v * kernel t v)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [kernel, sub_mul, ite_mul, one_mul, zero_mul]
      ring
    _ = reflectCell (kernel t) (some s) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [reflectCell]
    _ = _ := by simp [reflect_kernel]

private lemma kernel_sum (v : Option R) :
    ∑ r : R, kernel r v = if v = none then Real.sqrt (Fintype.card R) else 0 := by
  have hn : Real.sqrt (Fintype.card R) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  cases v with
  | none =>
    simp [kernel, tilt]
    field_simp
    linarith
  | some r =>
    simp [kernel, tilt, Finset.sum_sub_distrib]
    field_simp
    linarith
private lemma encode_orthog (s t : M → R) :
    ∑ d, encode s d * encode t d = if s = t then 1 else 0 := by
  have prod_expand := Fintype.prod_sum (κ := fun _ : M => Option R)
    (fun x r => kernel (s x) r * kernel (t x) r)
  simp only [kernel_orthog, Finset.prod_mul_distrib] at prod_expand
  unfold encode
  rw [← prod_expand]
  split
  · subst t; simp
  · rename_i h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

private lemma encode_sum (d : DB M R) :
    ∑ t, encode t d = if d = fun _ => none then Real.sqrt (Fintype.card (M → R)) else 0 := by
  have prod_expand := Fintype.prod_sum (κ := fun _ : M => R) (fun x r => kernel r (d x))
  simp only [kernel_sum] at prod_expand
  unfold encode
  rw [← prod_expand]
  split
  · subst d
    simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  · rename_i h
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

omit [Fintype W] in
lemma pure_blank (u : Vec W) :
    pureTable (M:=M) (R:=R) (fun _ => u) = blank u := by
  funext ⟨d,w⟩
  simp only [pureTable, blank, ← Finset.sum_mul, encode_sum]
  split
  · rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · simp

omit [Nonempty R] in
private lemma encode_update (t : M → R) (d : DB M R) (x : M) (v : Option R) :
    encode t (Function.update d x v) = eraseKernel t d x * kernel (t x) v := by
  rw [encode, ← Finset.prod_erase_mul _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

omit [Nonempty R] in
private lemma reflect_series {I : Type} [Fintype I] (c : ℝ) (A : I → ℝ)
    (B : I → Vec (Option R)) (v : Option R) :
    reflectCell (fun j => c * ∑ i, A i * B i j) v =
      c * ∑ i, A i * reflectCell (B i) v := by
  unfold reflectCell
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype W] in
lemma pure_rot (a : W → Option M) (u : (M → R) → Vec W) (d : DB M R) (w : W)
    (x : M) (h : a w = some x) :
    rot a (pureTable u) (d,w) = (Real.sqrt (Fintype.card (M → R)))⁻¹ *
      ∑ t, eraseKernel t d x * (if d x = some (t x) then 1 else 0) * u t w := by
  simp only [rot, h, pureTable, encode_update]
  simp_rw [mul_right_comm (eraseKernel _ _ _) _ (u _ w)]
  rw [reflect_series _ (fun t => eraseKernel t d x * u t w) (fun t => kernel (t x))]
  simp_rw [reflect_kernel]

private lemma encode_isometry (v : (M → R) → ℝ) :
    (∑ d, (∑ t, encode t d * v t)^2) = ∑ t, (v t)^2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, (∑ d, encode s d * encode t d) * (v s * v t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by simp [encode_orthog, ite_mul]

omit [Fintype W] in
private lemma pure_marginal (u : (M → R) → Vec W) (w : W) :
    (∑ d, (pureTable u (d,w))^2) = (∑ t, (u t w)^2) / Fintype.card (M → R) := by
  simp only [pureTable, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ← Finset.mul_sum]
  rw [encode_isometry (fun t => u t w), div_eq_mul_inv, mul_comm]

lemma pure_mass (u : (M → R) → Vec W) (win : W → Prop) :
    mass (cut (fun z => win z.2) (pureTable u)) = avg (fun t => mass (cut win (u t))) := by
  unfold mass avg
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (f := fun t w =>
    (cut win (u t) w)^2), div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : win w
  · simp only [cut, hw, ite_true]
    simpa only [div_eq_mul_inv] using pure_marginal u w
  · simp [cut, hw]
end FO
