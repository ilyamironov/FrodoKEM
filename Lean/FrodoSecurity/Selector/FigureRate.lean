import Selector.FigureCellDefs
import Selector.FigureKeysDefs
import Selector.FigureTable

/-! The single-key error in the weighted Figure 5 coupling is the
empirical error over the very same tagged encryption table. -/
namespace Frodo.Security.Figure5Matching
open Frodo Figure5Profile Figure5Expansion DeferredSampling
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open UCCAAverage (expect)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

def keyFrom (p : Profile) (pr : Primitives) (k : Seed p) (z : Bytes 16) :=
  let o := AlgebraicIetf.ops p pr
  Algebraic.pkeKeygen o (o.matrixSeed z) k

private theorem const_rate {PK SK C M R : Type} [Fintype M] [Nonempty M] [Fintype R]
    (P : Games.ExplicitPKE PK SK C M R) (pair : PK × SK) (f : R → ℝ)
    (eq : ∀ m r, (if P.decrypt pair.2 (P.encrypt pair.1 m r) ≠ m then (1:ℝ) else 0) = f r)
    (nn : ∀ r, 0 ≤ f r) : userRate P pair = mean f := by
  unfold userRate
  apply le_antisymm
  · apply failureRate_le
    · exact div_nonneg (Finset.sum_nonneg fun r _ => nn r) (Nat.cast_nonneg _)
    · intro i m
      exact le_of_eq (congrArg mean (funext (eq m)))
  · let m := Classical.arbitrary M
    rw [← congrArg mean (funext (eq m))]
    exact failure_le P (fun _ : Fin 1 => pair) 0 m

theorem empirical_user (p : Profile) (base : Primitives) (T : RawTable p)
    (k : Seed p) (z : Bytes 16) :
    let pr := primitives p base (unpack p T)
    userRate (pke p pr) (keyFrom p pr k z) =
      mean (fun r : Seed p => bufferBad p (T (.inl k)) (T (.inr r))) := by
  intro pr
  apply const_rate
  · intro m r
    unfold bufferBad
    have h := table_failure_iff p base (unpack p T) ((AlgebraicIetf.ops p pr).matrixSeed z) k r m
    split
    next yes => exact (ite_eq_left (h.mp yes)).symm
    next no => exact (ite_eq_right (mt h.mpr no)).symm
  · intro r
    unfold bufferBad
    split <;> norm_num

open private bind_expect ret_expect draw_expect from SecurityProofs.Figure5.ResidualDuplicate in
theorem one_key_mean (p : Profile) (pr : Primitives)
    (f : Pub p × Algebraic.Mat p.d p.n 8 → ℝ) :
    expect (pke p pr).keygen f =
      mean (fun t : Seed p × Bytes 16 => f (keyFrom p pr t.1 t.2)) := by
  change expect (coins p >>= fun x => pure (keyFrom p pr x.1 x.2)) f = _
  rw [bind_expect, mean_prod]
  simp only [coins, bind_expect, ret_expect, draw_expect]

end
end Frodo.Security.Figure5Matching
