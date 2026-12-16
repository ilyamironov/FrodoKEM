import Selector.CertSupport

/-! The seeded-column comparison is computational. For each fixed seed
the support of a genuine column is an image of 1,280 samples, each with
only 25 possible values. This argument asserts no bound on the cost of
the support test, or on the advantage of any specific selector. -/

namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic
open GHS25.Selector.Shift
open GHS25.Selector.Shift.Frodo (Design seedColumnGap)
open scoped Classical GHS25.Selector.Shift.Frodo
open Finset
noncomputable section

private theorem accept_support {X : Type} [Fintype X] (p : Law X) (f : X → ℝ)
    (h : ∀ x, p.mass x ≠ 0 → f x = 1) : p.avg f = 1 := by
  refine Eq.trans ?_ p.total
  unfold Law.avg
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p.mass x = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_one]

private theorem uniform_on_set {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (S : Finset Y) (k : ℕ) (h : S.card * 2^k ≤ Fintype.card Y) :
    (Law.uniform Y).avg (fun y => if y ∈ S then 1 else 0) ≤ 1/(2:ℝ)^k := by
  have hcard : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [Law.avg, Law.uniform, mul_ite, mul_one, mul_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hcard (by positivity), one_mul]
  exact_mod_cast h

private theorem support_gap {X W Y Z : Type} [Fintype X] [Fintype W] [Fintype Y]
    [Nonempty Y] [DecidableEq Y] [Fintype Z] [Nonempty Z] (μ : Law X) (expand : W → X)
    (encodes : ∀ x, μ.mass x ≠ 0 → ∃ a, expand a = x)
    (f : Z → X → X → Y) (k : ℕ) (size : Fintype.card (W × W) * 2^k ≤ Fintype.card Y) :
    ∃ T : Z → Y → ℝ, (∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) ∧
      1 - 1/(2:ℝ)^k ≤
        |(Law.uniform Z).avg (fun z => μ.avg fun s => μ.avg fun e => T z (f z s e)) -
          (Law.uniform Z).avg (fun z => (Law.uniform Y).avg (T z))| := by
  let g (z : Z) (w : W × W) :=
    f z (expand w.1) (expand w.2)
  let S (z : Z) := univ.image (g z)
  let T (z : Z) (y : Y) : ℝ := if y ∈ S z then 1 else 0
  refine ⟨T, fun z y => ?_, ?_⟩
  · unfold T
    split <;> simp
  · have real (z : Z) : μ.avg (fun s => μ.avg (fun e => T z (f z s e))) = 1 := by
      apply accept_support
      intro s hs
      apply accept_support
      intro e he
      obtain ⟨a, rfl⟩ := encodes s hs
      obtain ⟨b, rfl⟩ := encodes e he
      unfold T
      apply ite_eq_left
      exact mem_image_of_mem (g z) (mem_univ (a,b))
    have flat (z : Z) : (Law.uniform Y).avg (T z) ≤ 1/(2:ℝ)^k := by
      apply uniform_on_set (S z) k
      refine le_trans (Nat.mul_le_mul_right _ ?_) size
      exact card_image_le.trans_eq card_univ
    apply le_trans _ (le_abs_self _)
    apply sub_le_sub
    · exact (accept_support _ _ fun z _ => real z).ge
    · exact ((Law.uniform Z).avg_mono flat).trans_eq ((Law.uniform Z).avg_const _)

private abbrev Label640 := Fin 640 → Fin 25

private def expand640 (w : Label640) : PKE.Vec 15 640 :=
  fun i => (Cert640.ix (w i).val : Cert640.X)

private theorem encode640 (x : PKE.Vec 15 640)
    (hx : (Cert640.χ.iid (Fin 640)).mass x ≠ 0) : ∃ w, expand640 w = x := by
  simp only [Law.iid] at hx
  have point (i : Fin 640) : ∃ r : Fin 25, (Cert640.ix r.val : Cert640.X) = x i := by
    obtain ⟨n,hn,he⟩ := Cert640.mass_ne (x i) (prod_ne_zero_iff.mp hx i (mem_univ i))
    exact ⟨⟨n,hn⟩,he⟩
  exact ⟨fun i => (point i).choose, funext fun i => (point i).choose_spec⟩

private theorem size640 :
    Fintype.card (Label640 × Label640) * 2^3200 ≤ Fintype.card (PKE.Vec 15 640) := by
  simp only [Label640, PKE.Vec, Residue, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  decide +kernel

/-- Every fixed public matrix generator admits a statistical test with
near-unit absolute gap for the exact Frodo-640 sampler. -/
theorem seeded_support640 {Z : Type} [Fintype Z] [Nonempty Z]
    (Gen : Z → Design (Residue 15) 640) :
    ∃ T : Z → PKE.Vec 15 640 → ℝ,
      (∀ z y, 0 ≤ T z y ∧ T z y ≤ 1) ∧
      1 - 1/(2:ℝ)^3200 ≤ seedColumnGap Gen Cert640.χ T := by
  exact support_gap (Cert640.χ.iid (Fin 640)) expand640 encode640
    (fun z => PKE.colFrom (Gen z)) 3200 size640

end
end Frodo.Security.Figure5Matching
