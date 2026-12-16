import Selector.FigureCellDefs
import Selector.FigureTable

/-! A key buffer and a fresh encryption buffer have the same failure
probability as the two independently tagged entries at fixed seed labels. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open DeferredSampling
open Figure5Profile (Seed)
open Figure5Expansion (Table tableLaw tableFailureMass table4)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 500000

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling
open private Figure5Expansion.bad Figure5Expansion.mean_test
  from SecurityProofs.Figure5.ExpansionCorrectness

private theorem two_entries {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i j : I) (ne : i ≠ j) (f : V → V → ℝ) :
    mean (fun t : I → V => f (t i) (t j)) = mean (fun v => mean (f v)) := by
  rw [DeferredSampling.resample i (fun t v => f v (t j))]
  simp only [Function.update_of_ne ne.symm]
  apply congrArg mean
  funext v
  rw [DeferredSampling.resample j (fun _ w => f v w)]
  simp only [mean_const]

/-- Exact bridge to the byte-level decoding failure certificate. -/
theorem bufferRate_eq (p : Profile) :
    mean (bufferRate p) = (tableFailureMass p).toReal := by
  let s : Seed p := Vector.replicate p.seedSEBytes 0
  let test := fun T : Table p => Figure5Expansion.bad p T s s
  have exact_mass : ((tableLaw p).map test) true = tableFailureMass p := by
    refine Eq.trans ?_ (Figure5Expansion.bad_mass p s s)
    apply congrArg (fun f => ((tableLaw p).map f) true)
    funext T
    exact decide_eq_decide.mpr Iff.rfl
  rw [← exact_mass, ← Figure5Expansion.mean_test, unpack_mean]
  simp only [test, Figure5Expansion.bad, decide_eq_true_eq]
  exact (two_entries (.inl s : Seed p ⊕ Seed p) (.inr s) (by simp) (bufferBad p)).symm

theorem bufferRate_lt (p : Profile) : mean (bufferRate p) < table4 p :=
  (bufferRate_eq p).trans_lt (Figure5Expansion.tableFailureMass_lt p)

theorem bufferRate_nonneg (p : Profile) (v : Buffers p) : 0 ≤ bufferRate p v := by
  apply (mean_const (X:=Buffers p) 0).symm.trans_le
  apply mean_le
  intro w
  unfold bufferBad
  split <;> norm_num

end
end Frodo.Security.Figure5Matching
