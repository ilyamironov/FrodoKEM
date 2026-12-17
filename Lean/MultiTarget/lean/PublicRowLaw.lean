import PublicRows
import StandardDLWE
import SecurityProofs.Figure5.MixtureSecurity

/-!
The setup in the DLWE reduction samples a matrix for every seed and the
independent high bits discarded by Gen. Packing both gives the same mean
as sampling the public SHAKE oracle, even for tests of the whole table.
-/
namespace Frodo.Security.SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5MixtureSecurity (mean)
open GHS25.Selector.Shift (Law)
open GHS25.Selector.Shift.Frodo (matrixSetup)
open scoped Classical
noncomputable section

private theorem uniform_setup_mean {H S M T : Type}
    [Fintype H] [Nonempty H] [Fintype S] [DecidableEq S]
    [Fintype M] [Nonempty M] [Fintype T] [Nonempty T]
    (e : H × (S → M) ≃ T) (f : H × (S → M) → ℝ) :
    (matrixSetup (Law.uniform H) S M).avg f =
      mean (flat T) (fun r => f (e.symm r)) := by
  unfold Law.avg mean
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  simp only [Equiv.symm_apply_apply, matrixSetup, GHS25.Selector.Seed.joint,
    Law.iid, Law.uniform, Finset.prod_const, Finset.card_univ, flat,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    Nat.cast_mul, Nat.cast_pow, one_div, inv_pow, mul_inv]

/-- Exact equality for every score on the high bits and matrix table. -/
theorem matrixSetup_mean (p : Profile) (f : High p × Matrices p → ℝ) :
    (matrixSetup (Law.uniform (High p)) Seed (Algebraic.Mat p.d p.n p.n)).avg f =
      mean (flat (RawOracle p)) (fun r => f ((paddedRows p).symm r)) :=
  uniform_setup_mean (paddedRows p) f

end
end Frodo.Security.SHAKEMatrix
