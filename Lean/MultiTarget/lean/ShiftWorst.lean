import ShiftCertificate
import CoherentAccess

/-! A fresh worst-user bound without a shift or a selector hypothesis.
For each column, pay every user's positive excess and bound every remaining
product by the Euclidean norm of the products across users. -/
open Frodo.Security.Figure5Matching Frodo.Security.SeedOnly.Wire
open Frodo.KEM (Profile)
namespace GHS25.Selector.OneShift
open Shift Seed
open private Shift.Frodo.buffer_law from Selector.FigureFresh
open private SeedPrefix.unif_E from Selector.Actual
open scoped Classical
noncomputable section

/-- The product part of the worst-user bound, under the original word law. -/
def second (p : Profile) (u : ℝ) : ℝ :=
  64 * (profile p).c * Real.sqrt (u * ((wordLaw p).avg (fun x => ((profile p).w x)^2)) ^ (p.n+p.n))

private theorem product_square {X : Type} [Fintype X] (χ : Shift.Law X) (w : X → ℝ) (m : ℕ) :
    (χ.iid (Fin m)).avg (fun v => (∏ i, w (v i)) ^ 2) = (χ.avg (fun x => w x ^ 2)) ^ m := by
  unfold Shift.Law.avg
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  rfl

section Columns
variable {X : Type} [Fintype X] {u : ℕ}

private def columnCost (err w : X → ℝ) (c : ℝ) (t : Fin u × Fin 8 → X) (j : Fin 8) : ℝ :=
  (∑ i, err (t (i,j))) + radius (fun i => w (t (i,j))) * c

/-- Only the marginal at each user-column pair is needed after squaring. -/
private theorem column_mean (μ : Shift.Law X) (u : ℕ) (err w : X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (j : Fin 8) :
    (μ.iid (Fin u × Fin 8)).avg (fun t => columnCost err w c t j) ≤
      (u:ℝ) * μ.avg err + c * Real.sqrt (u * μ.avg (fun x => w x ^ 2)) := by
  let ν := μ.iid (Fin u × Fin 8)
  have total (f : X → ℝ) : E ν (fun t => ∑ i, f (t (i,j))) = (u:ℝ) * μ.avg f := by
    simp only [ν, E_sum, iid_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  change E ν (fun t => columnCost err w c t j) ≤ _
  unfold columnCost
  rw [E_add, E_mul, total, mul_comm _ c]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)
  apply Real.le_sqrt_of_sq_le
  refine (E_sq ν _).trans ?_
  have sq_radius (d : Fin u → ℝ) : radius d ^ 2 = ∑ i, d i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [sq_radius]
  exact (total (fun x => w x ^ 2)).le

end Columns

/-- The majorant applies pointwise to the actual padded key buffers. Its
mean uses the joint signed-column law of independent uniform buffers. -/
theorem worst_of_second (p : Profile) (u : ℕ) [NeZero u] {rows : Rows p} (valid : Checked p rows) :
    FreshMax p u (rareBound p u + second p u) := by
  let μ := (wordLaw p).iid (Fin (p.n+p.n))
  let w := fun v : Fin (p.n+p.n) → _ => ∏ i, (profile p).w (v i)
  let err := fun v => max (entry p v - (profile p).c * w v) 0
  let m := fun t => 8 * ∑ j, columnCost (u:=u) err w (profile p).c t j
  refine ⟨fun v => m (fun k => readKey p (v k.1) k.2), ?_, ?_, ?_⟩
  · intro v
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => add_nonneg
      (Finset.sum_nonneg fun i _ => le_max_right _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (profile p).c_nn))
  · intro v i
    refine (rate_bound p (v i)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
    intro j _
    have point (x) : entry p x ≤ err x + (profile p).c * w x :=
      sub_le_iff_le_add.mp (le_max_left _ _)
    refine (point (readKey p (v i) j)).trans (add_le_add ?_ ?_)
    · exact Finset.single_le_sum (f := fun l => err (readKey p (v l) j))
        (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    · rw [mul_comm (profile p).c]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (radius_bound (fun l => w (readKey p (v l) j)) i)) (profile p).c_nn
  · -- `freshMean` uses classical equality on users; `buffer_law` uses Fin equality.
    have eq : (fun a b : Fin u => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin u)) := Subsingleton.elim _ _
    rw [freshMean, eq, SeedPrefix.unif_E, Shift.Frodo.buffer_law μ (readKey p) (read_law p) m]
    unfold m
    rw [← Shift.Law.mul_avg, Shift.Law.avg_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      column_mean μ u err w (profile p).c_nn j) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    have mom : μ.avg (fun v => w v ^ 2) =
        ((wordLaw p).avg (fun x => ((profile p).w x)^2)) ^ (p.n+p.n) :=
      product_square (wordLaw p) (profile p).w _
    have rare : 64 * (u:ℝ) * μ.avg err ≤ rareBound p u :=
      excess_bound p rows valid (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mom]
    refine le_trans (le_of_eq ?_) (add_le_add rare (le_refl (second p u)))
    unfold second
    push_cast
    ring

end
end GHS25.Selector.OneShift
