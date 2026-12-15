import Selector.TapeLaw
import Selector.Sampler
import Selector.Price

/-!
# The raw Frodo cell as the public and actual selection experiment

The only information used about the implementation of the selector
concerns its output probabilities at fixed classical inputs. The rate
and the complete key-row law are derived from the scalar word sampler.
-/

open Frodo.Security Frodo.Algebraic Frodo.Security.GHSFrodo
open Frodo.Security.Spreadness
open scoped Classical
namespace GHS25.Selector.SeedPrefix
open Shift Shift.Frodo
noncomputable section
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 160000
set_option maxRecDepth 5000

variable {Ω U W I R H : Type} [Fintype Ω] [Fintype U] [DecidableEq U]
    [Fintype W] [Nonempty W] [Fintype I] [Fintype R] [Fintype H]
    {qXOF D n bits : ℕ} {B δ₁ : ℝ} {sample : W → Residue D} {χ : Law (Residue D)}

/-- The public-key marginal, including the columns computed from a
uniform raw cell, is the one used in the column tests. -/
def Public.frodo (M : Model Ω U I R (Cell W n) H qXOF B δ₁)
    (Q : Rule U D n)
    (hw : ∀ x, (Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hs : ∀ x, χ.mass (-x) = χ.mass x)
    (hf : M.failure = failure sample bits)
    (out : ∀ v i, mass M v i =
      ((Law.uniform (Shift.Frodo.Design (Residue D) n)).iid U).avg
        (fun A => Q.choose A ((Q.experiment χ).columns A (tapes (keyTapes sample) v)) i)) :
    Public M (Q.experiment χ) (p χ bits) where
  keyRow := keyTapes sample
  rows row := by
    refine Eq.trans ?_ (key_rows (n := n) hw hs row)
    apply congrArg (Law.avg (Law.uniform (Cell W n)))
    funext v
    by_cases h : keyTapes sample v = row
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  publicLaw := out
  rates v i := by
    rw [← M.rate, hf]
    exact raw_fresh bits hw (v i)

/-- Instantiation with the fork's exact 16-bit word sampler. -/
def Public.profile (P : _root_.Frodo.KEM.Profile)
    (M : Model Ω U I R (Cell (Fin 65536) P.n) H qXOF B δ₁)
    (Q : Rule U (width (SamplerLaw.level P)) P.n)
    (hf : M.failure = failure (Sampler.sample P) (FailureLaw.messageBits (SamplerLaw.level P)))
    (out : ∀ v i, mass M v i =
      ((Law.uniform (Shift.Frodo.Design (Residue (width (SamplerLaw.level P))) P.n)).iid U).avg
        (fun A => Q.choose A ((Q.experiment (Sampler.law (SamplerLaw.level P))).columns
          A (tapes (keyTapes (Sampler.sample P)) v)) i)) :
    Public M (Q.experiment (Sampler.law (SamplerLaw.level P)))
      (p (Sampler.law (SamplerLaw.level P)) (FailureLaw.messageBits (SamplerLaw.level P))) :=
  Public.frodo M Q (Sampler.uniform_sample P) (Sampler.symmetric _) hf out

end
end GHS25.Selector.SeedPrefix
