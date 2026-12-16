import Selector.CertLagData

/-! Integer certificates of the tilted transform coefficients for all
25 lags and all 13 possible absolute sampler outputs. -/
namespace Frodo.Security.Figure5Matching.Cert640

private def spot (x l : ℕ) : Bool :=
  decide (lag x l * lagDen x ≤ lagNum x l * scale ∧
    lagNum x l * scale ≤ (lag x l + 1) * lagDen x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem table_ok : ∀ x : Fin 13, ∀ l : Fin 25, spot x.val l.val = true := by
  decide +kernel

private theorem inequalities (x l : ℕ) (hx : x < 13) (hl : l < 25) :
    lag x l * lagDen x ≤ lagNum x l * scale ∧
    lagNum x l * scale ≤ (lag x l + 1) * lagDen x :=
  of_decide_eq_true (table_ok ⟨x,hx⟩ ⟨l,hl⟩)

theorem lag_lower (x l : ℕ) (hx : x < 13) (hl : l < 25) :
    (lag x l : ℝ) / scale ≤ (lagNum x l : ℝ) / lagDen x := by
  rw [div_le_div_iff₀ (by unfold scale; positivity) (by unfold lagDen; positivity)]
  exact_mod_cast (inequalities x l hx hl).1

theorem lag_upper (x l : ℕ) (hx : x < 13) (hl : l < 25) :
    (lagNum x l : ℝ) / lagDen x ≤ ((lag x l : ℝ) + 1) / scale := by
  rw [div_le_div_iff₀ (by unfold lagDen; positivity) (by unfold scale; positivity)]
  exact_mod_cast (inequalities x l hx hl).2

end Frodo.Security.Figure5Matching.Cert640
