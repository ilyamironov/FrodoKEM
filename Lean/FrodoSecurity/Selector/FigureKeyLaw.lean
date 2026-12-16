import Selector.FigureKeyLawSlots
import Selector.FigureKeysDefs

/-! Each key column is recoded as the error column followed by the
negated secret column. The symmetric scalar law makes all coordinates
in the eight recoded tapes independent with the same distribution. -/
namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (Batch signedPair)
open DeferredSampling SampleBudget AdaptiveNoise
open scoped Classical
noncomputable section
attribute [local instance] slotsRing

private def recode (d n : ℕ) : (KeySlot n → Residue d) ≃ Batch (Residue d) n where
  toFun k j := signedPair d n (fun i => k (keyS i j), fun i => k (keyE i j))
  invFun v
    | .inl (i,j) => ((signedPair d n).symm (v j)).1 i
    | .inr (i,j) => ((signedPair d n).symm (v j)).2 i
  left_inv k := by
    funext a
    rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv v := by
    funext j
    exact (signedPair d n).apply_symm_apply (v j)

private theorem batch_law {d n : ℕ} (χ : Law (Residue d))
    (symm : ∀ x, χ.mass (-x) = χ.mass x) (f : Batch (Residue d) n → ℝ) :
    (χ.iid (KeySlot n)).avg (fun k => f (recode d n k)) =
      ((χ.iid (Fin (n+n))).iid (Fin 8)).avg f := by
  unfold Law.avg
  rw [← (recode d n).sum_comp (fun v => ((χ.iid (Fin (n+n))).iid (Fin 8)).mass v * f v)]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (· * f (recode d n k))
  change (∏ a, χ.mass (k a)) = ∏ j, ∏ a, χ.mass (recode d n k j a)
  simp only [KeySlot, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fin.prod_univ_add, recode, Equiv.coe_fn_mk, signedPair, Fin.addCases_left,
    Fin.addCases_right, symm, keyS, keyE, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1 <;> apply Finset.prod_comm

theorem read_law (p : Profile) (f : Batch (Residue p.d) p.n → ℝ) :
    mean (fun v : Buffers p => f (readKey p v)) =
      (((wordLaw p).iid (Fin (p.n+p.n))).iid (Fin 8)).avg f := by
  rw [mean_prod]
  simp only [readKey, mean_const]
  apply Eq.trans _ (batch_law (wordLaw p) (wordLaw_symm p) f)
  exact @slots_law p .key (inferInstanceAs (DecidableEq (KeySlot p.n)))
    (fun k => f (recode p.d p.n k))

end
end Frodo.Security.Figure5Matching
