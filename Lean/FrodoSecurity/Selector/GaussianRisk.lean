import Selector.GaussianTest
import Selector.GaussianSwitch
import Selector.FigureJointCore

/-! # Charging the Gaussian test directly to decryption failure

A single bound on ten explicit Gaussian experiments suffices. The count
of active frequencies does not multiply their gap. -/
open GHS25.Selector GHS25.Selector.Shift GHS25.Selector.Shift.Law Finset
open scoped Classical
namespace Frodo.Security.Gaussian
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

variable {H X J I M Y S : Type} [Fintype H] [Fintype X] [Fintype J]
  [Fintype I] [Fintype M] [Fintype Y] [Fintype S] [Nonempty S]
  [Nonempty I] [Nonempty M] [DecidableEq I] [DecidableEq J]
  [AddCommGroup X] [DecidableEq X] [AddCommGroup Y]
  {χ : Law X} {h : (Fin 1280 → X) → ℝ}

def profile (d c : ℕ) (B l : ℝ) : Prop :=
  (d = 11 ∧ c = 110 ∧ B = 1 ∧ l = 0.135) ∨
  (d = 13 ∧ c = 49 ∧ B = 1.72 ∧ l = 0.06)

theorem profile.range {d c : ℕ} {B l : ℝ} (hp : profile d c B l) :
    1 ≤ B ∧ 0 ≤ l ∧ l < 1 ∧ 2*(1280:ℝ)*(c/2^21) ≤ 1 := by
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> norm_num

def GapBound (A : S → (Fin 1280 → ℤ) → Y) (T : S → Y → ℝ)
    (d c : ℕ) (e : ℝ) : Prop :=
  ∀ j : ℕ, j < 10 → decisionGap A (test A T j d (c/2^21)) bin ≤ e

omit [AddCommGroup X] in
private theorem shifted_bound (cast : ℤ → X)
    (K : (Fin 1280 → X) → ℝ)
    (A : S → (Fin 1280 → ℤ) → Y) (T : S → Y → ℝ)
    (ha : ∀ s x v, A s (x+v) = A s x + A s v)
    (ht : ∀ s y, 0 ≤ T s y ∧ T s y ≤ 1)
    (link : ∀ x, kernel A T x = K (fun i => cast (x i)))
    (hm : ∀ y, χ.mass y = ∑ i ∈ Icc (-12:ℤ) 12, if cast i = y then frodoMass i else 0)
    (ord : (∑ z, (∏ i, χ.mass (z i)) * K z) ≤ 1 / 2^32)
    {d c : ℕ} {B l e : ℝ} (hp : profile d c B l) (he : 0 ≤ e) (gap : GapBound A T d c e)
    (j : ℕ) (hj : j < 10) (p : X → ℝ)
    (hs : ∀ y, p y = ∑ i ∈ Icc (-14:ℤ) 14, if cast i = y then shifted frodoMass j false i else 0) :
    (∑ z, (∏ i, p (z i)) * K z) * 2^32 ≤ factor B l e := by
  have idk := funext link
  have h0 : prob 1280 (kernel A T) frodoMass ≤ 1/2^32 := by
    rw [idk, prob_push cast K _ _ _ _ hm]
    · exact ord
    · intro x hx
      rw [mem_Icc] at hx
      exact frodoMass_zero _ (by omega)
  have h1 : prob 1280 (kernel A T) (shifted frodoMass j false) =
      ∑ z, (∏ i, p (z i)) * K z := by
    rw [idk]
    apply prob_push _ _ _ _ _ _ hs
    intro x hx
    rw [mem_Icc] at hx
    exact shifted_zero j x (by omega)
  rw [← h1]
  have hb := kernel_bounds A T ht
  apply switch_bound hp hj he (fun x => (hb x).1) (fun x => (hb x).2) h0
  have id := gap_identity A T bin_nonneg bin_hasSum ha ht hj d
    (h := (c:ℝ)/2^21) (by simpa using hp.range.2.2.2) (by positivity)
  rw [Nat.cast_ofNat] at id
  exact id.trans_le (mul_le_mul_of_nonneg_left (gap j hj) (by norm_num))

theorem risk_le (μ : Law H) (E : H → Experiment I (Fin 8) M (Fin 1280 → X) Y)
    (F : Estimate J χ (Fintype.card I) h)
    (hu : (Fintype.card I : ℝ) = 2^32)
    (law : ∀ a, (E a).χ = χ.iid (Fin 1280))
    (cast : ℤ → X) (idx : J → ℕ)
    (act : ∀ j ∈ F.active, idx j < 10)
    (hm : ∀ y, χ.mass y = ∑ i ∈ Icc (-12:ℤ) 12, if cast i = y then frodoMass i else 0)
    (hs : ∀ j y, conv χ.mass (F.shifts j).mass y = ∑ i ∈ Icc (-14:ℤ) 14,
      if cast i = y then shifted frodoMass (idx j) false i else 0)
    (A : S → (Fin 1280 → ℤ) → Y) (T : S → Y → ℝ)
    (ha : ∀ s x v, A s (x+v) = A s x + A s v)
    (ht : ∀ s y, 0 ≤ T s y ∧ T s y ≤ 1)
    (link : ∀ x, kernel A T x = μ.avg (fun a => (E a).K (fun i => cast (x i))))
    {d c : ℕ} {B l e : ℝ} (hp : profile d c B l) (he : 0 ≤ e) (gap : GapBound A T d c e)
    (p : Tapes I X 1280 → I → ℝ) (hp' : ∀ t i, p t i ≤ 8 * ∑ k, h (t (i,k))) :
    μ.avg (fun a => (E a).risk p) ≤ factor B l e * F.delta := by
  let K := fun x => μ.avg (fun a => (E a).K x)
  have hb (x) : 0 ≤ K x ∧ K x ≤ 1 := μ.avg_bounds fun a => (E a).K_bounds x
  have ord : (∑ z, (∏ i, χ.mass (z i)) * K z) ≤ 1 / 2^32 := by
    have ht' := (μ.avg_mono fun a => (E a).ordinary_le).trans_eq (μ.avg_const _)
    simp only [law, avg, iid, hu, mul_sum] at ht'
    simp only [K, avg, mul_sum]
    rw [sum_comm]
    simpa only [mul_left_comm] using ht'
  have hu' : 0 < (Fintype.card I : ℝ) := by rw [hu]; positivity
  let b := (factor B l e - 1)/(2*Fintype.card I)
  have hr := factor_ge_one B l e hp.range.1 hp.range.2.1 hp.range.2.2.1 he
  have hb' : 0 ≤ b := div_nonneg (sub_nonneg.mpr hr) (by positivity)
  have id : 1 + 2 * (Fintype.card I : ℝ) * b = factor B l e := by
    unfold b
    rw [mul_div_cancel₀ _ (by positivity : 2*(Fintype.card I : ℝ) ≠ 0)]
    ring
  have bound (j : J) (hj : j ∈ F.active) :
      (∑ z, (∏ i, conv χ.mass (F.shifts j).mass (z i)) * K z) ≤
      1 / (Fintype.card I : ℝ) + 2 * b := by
    have a := shifted_bound cast K A T ha ht link hm ord hp he gap (idx j) (act j hj)
      _ (hs j)
    rw [← hu] at a
    apply (mul_le_mul_iff_left₀ hu').mp
    rw [← id] at a
    refine a.trans_eq ?_
    field_simp
  have agg := Frequency.aggregate (ρ:=fun j => conv χ.mass (F.shifts j).mass)
    F.active χ.nonneg F.cpos F.mpos (fun x => (hb x).1) (fun x => (hb x).2)
    F.env hu' hb' F.order (fun j _ => conv_nonneg χ (F.shifts j))
    (fun j hj => conv_pos χ (F.shifts j) (F.positive j hj)) F.Upos F.npos
    bound F.moment F.root
  rw [id] at agg
  apply (μ.avg_mono fun a => (E a).risk_le χ (law a) h p hp').trans
  simp only [← mul_avg, avg_sum, ← avg_mul]
  exact (mul_le_mul_of_nonneg_left agg (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    (mul_left_comm _ _ _)
end
end Frodo.Security.Gaussian
