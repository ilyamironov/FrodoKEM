import Selector.FigureNoiseBase
import Selector.ClassicalModel

/-! The shared-table correction needs a bound on the mean of the
worst fresh rate. A sum over users suffices for this correction. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open DeferredSampling
open Figure5Expansion (table4)
open GHS25.Selector
open Shift.Law (uniform)
open Seed (E)
open scoped Classical
noncomputable section

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling

private theorem unif_mean {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) :
    E (uniform V) f = mean f := by
  simp only [Seed.E, uniform, mean, ← Finset.mul_sum, div_eq_inv_mul, mul_one]

private def sumNoise {U V : Type} [Fintype U] [Fintype V] [Nonempty V]
    (u : ℕ) (card : Fintype.card U = u) (δ : ℝ)
    (r : V → ℝ) (bad : V → V → ℝ) (bin : ∀ v w, bad v w = 0 ∨ bad v w = 1)
    (avg : ∀ v, mean (bad v) = r v) (single : mean r ≤ δ) (nn : ∀ v, 0 ≤ r v) :
    ClassicalAccess.Noise U V ((u:ℝ) * δ) δ where
  p := r
  failure := bad
  binary := bin
  rate v := (unif_mean (bad v)).trans (avg v)
  single := (unif_mean r).trans_le single
  m v := ∑ i, r (v i)
  mpos v := Finset.sum_nonneg fun i _ => nn (v i)
  rates v i := ⟨nn (v i), Finset.single_le_sum (fun j _ => nn (v j)) (Finset.mem_univ i)⟩
  maximum := by
    have row (i : U) :
        E (uniform (U → V)) (fun v => r (v i)) ≤ δ := by
      rw [unif_mean, DeferredSampling.resample i (fun _ w => r w)]
      simp only [mean_const]
      exact single
    rw [Seed.E_sum]
    simpa only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)

/-- The loss u times Table 4 is used only to price the key-table
correction. The main selected error has its own one-column bound. -/
def bufferNoise (p : Profile) (u : ℕ) :
    ClassicalAccess.Noise (Fin u) (Buffers p) ((u:ℝ) * table4 p) (table4 p) :=
  sumNoise u (Fintype.card_fin u) (table4 p) (bufferRate p) (bufferBad p)
    (by intro v w; unfold bufferBad; split <;> simp) (fun _ => rfl)
    (bufferRate_lt p).le (bufferRate_nonneg p)

end
end Frodo.Security.Figure5Matching
