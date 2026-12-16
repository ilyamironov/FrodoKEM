import SecurityProofs.Figure5.ResidualProfile
import SecurityProofs.Figure5.ExpansionLaw
import SecurityProofs.Figure5.MixtureSecurity

/-! Draw the map from master seeds to matrix seeds independently of the
tagged expansion table. Both functions are shared by all users. -/
namespace Frodo.Security.Figure5Matching
open Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean mean_mono const_mean)
open Frodo.KEM (Profile)
open Frodo.Ietf (Bytes Primitives)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 500000

attribute [local instance] keyFintype secretFintype

abbrev SeedMap := Bytes 16 → Bytes 16
abbrev Setup (p : Profile) := SeedMap × Table p

def setupLaw (p : Profile) : PMF (Setup p) :=
  (PMF.uniformOfFintype SeedMap).bind fun g => (tableLaw p).map fun T => (g,T)

theorem setup_mean (p : Profile) (f : Setup p → ℝ) :
    mean (setupLaw p) f =
      DeferredSampling.mean (fun g : SeedMap => mean (tableLaw p) (fun T => f (g,T))) := by
  have product {X Y : Type} [Fintype X] [Nonempty X] (μ : PMF Y) (x : X) (y : Y) :
      ((PMF.uniformOfFintype X).bind fun a => μ.map fun b => (a,b)) (x,y) =
        (Fintype.card X : ℝ≥0∞)⁻¹ * μ y := by
    rw [PMF.bind_apply, tsum_eq_single x, PMF.uniformOfFintype_apply]
    · simp [PMF.map_apply]
    · intro h ne
      simp [PMF.map_apply, Ne.symm ne]
  have atom (g : SeedMap) (T : Table p) :
      setupLaw p (g,T) = (Fintype.card SeedMap : ℝ≥0∞)⁻¹ * tableLaw p T :=
    product (tableLaw p) g T
  unfold mean DeferredSampling.mean
  rw [Fintype.sum_prod_type]
  simp only [atom, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]

/-- For a fixed expansion table, only the independent matrix-seed map
enters the bound on duplicate public keys. -/
theorem mean_seed_cost (p : Profile) (family : SeedMap → Primitives)
    (table : ∀ g z, (Frodo.AlgebraicIetf.ops p (family g)).matrixSeed z = g z) (u : ℕ) :
    mean (setupLaw p) (fun x => duplicate (pke p (primitives p (family x.1) x.2)) (wire p) u) ≤
      (u.choose 2 : ℝ) * (2 / (2 : ℝ)^128) := by
  have eq (f : Fin u → Bits) :
      collision f = if Function.Injective f then (0 : ℝ) else 1 := by
    unfold collision
    by_cases h : Function.Injective f <;> simp only [h,ite_true,ite_false]
  rw [setup_mean]
  have swap (f : SeedMap → Table p → ℝ) :
      DeferredSampling.mean (fun g => mean (tableLaw p) (f g)) =
      mean (tableLaw p) (fun T => DeferredSampling.mean (fun g => f g T)) := by
    unfold DeferredSampling.mean mean
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  rw [swap]
  apply le_trans _ (const_mean (tableLaw p) _).le
  apply mean_mono
  intro T _
  simp only [duplicate,eq]
  exact ideal_duplicate_bound p u (fun g => primitives p (family g) T)
    (fun g z => (master_seed p (family g) T z).trans (table g z))

end
end Frodo.Security.Figure5Matching
