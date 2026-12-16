import Selector.FigureJoint

/-! When convolution leaves the sampler law unchanged, the shifted
selection mass is already the ordinary one. Averaging over the embedded
user bounds this mass without a computational assumption. -/
open Frodo.Algebraic Frodo.Security
open Frodo.Security.DeferredSampling (mean)
open scoped Classical
noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {H Z V : Type} [Fintype H] [Nonempty H] [Fintype Z] [Nonempty Z] [Fintype V]
    {D B n L u : ℕ} [NeZero u] {χ : Law (Residue D)}

/-- The certificate bounds every public selection rule when its shifts
preserve the noise law, even with arbitrary shared setup. -/
theorem selected_joint_unshifted (Q : H → SeedRule (Fin u) Z D n)
    (A : H → Z → Design (Residue D) n) (read : V → Fin 8 → Tape (Residue D) n) (rate : V → ℝ)
    (law : ∀ f, mean (fun v => f (read v)) = ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f)
    (bound : ∀ v, rate v ≤ 8 * ∑ j, cellRate χ (decode D B) (read v j))
    (F : Certificate χ (Fintype.card (Fin u)) B L)
    (unshifted : ∀ j, conv χ.mass (F.shifts j).mass = χ.mass) :
    mean (fun h => mean (fun z : Fin u → Z => mean (fun v : Fin u → V =>
      ∑ i, (Q h).choose z (fun k => response (A h (z k.1)) (read (v k.1) k.2)) i * rate (v i)))) ≤
      (F.estimate n).delta := by
  apply selected_joint_of_risk Q A read rate law bound
  refine le_trans ?_ ((Law.uniform H).avg_const _).le
  apply Law.avg_mono
  intro h
  let E := (Q h).experiment (A h) χ
  let G := F.estimate n
  have hu : (0:ℝ) < Fintype.card (Fin u) := by exact_mod_cast Fintype.card_pos
  have agg := Frequency.aggregate (ρ := fun j => conv χ.mass (F.shifts j).mass) (e:=0)
    G.active χ.nonneg G.cpos G.mpos (fun x => (E.K_bounds x).1) (fun x => (E.K_bounds x).2)
    G.env hu le_rfl G.order (fun j _ => conv_nonneg χ (F.shifts j))
    (fun j hj => conv_pos χ (F.shifts j) (F.positive j hj)) G.Upos G.npos
    (fun j _ => by rw [unshifted j, mul_zero, add_zero]; exact E.ordinary_le)
    G.moment G.root
  rw [mul_zero, add_zero, one_mul] at agg
  refine (E.risk_le χ rfl (cellRate χ (decode D B)) _ (fun _ _ => le_rfl)).trans ?_
  exact mul_le_mul_of_nonneg_left agg (by norm_num : (0:ℝ) ≤ 64)

end GHS25.Selector.Shift.Frodo
