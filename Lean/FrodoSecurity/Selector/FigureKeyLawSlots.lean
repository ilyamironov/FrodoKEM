import Selector.FigureBuffers
import Selector.FigureSeeded

/-! Reading ideal key and encryption buffers gives independent residues
with the Table 3 law. The byte offsets and little-endian decoding come
from the same IETF buffer lemma used for honest correctness. -/
namespace Frodo.Security.Figure5Matching
open Frodo.Algebraic
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open DeferredSampling SampleBudget AdaptiveNoise
open scoped Classical ENNReal
noncomputable section
local instance slotsRing (d : ℕ) : CommRing (Residue d) := Fin.instCommRing (2 ^ d)

/-- One IETF coefficient reduced modulo the profile's modulus. -/
def wordLaw (p : Profile) : Law (Residue p.d) where
  mass x := (((signedLaw p).map (fun z : ℤ => (z : Residue p.d))) x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    simpa only [mass,tsum_fintype] using
      (mass_sum ((signedLaw p).map (fun z : ℤ => (z : Residue p.d)))).tsum_eq

private theorem symmetric (l : Spreadness.Level) (d : ℕ) (hd : Spreadness.width l = d) :
    let μ := (FailureIntegral.noise l).map (fun z : ℤ => (z : Residue d))
    μ.map Neg.neg = μ := by
  subst d
  have h := FailureLaw.table_symmetry l
  rw [← FailureIntegral.noise_cast l] at h
  exact h

theorem wordLaw_symm (p : Profile) (x : Residue p.d) :
    (wordLaw p).mass (-x) = (wordLaw p).mass x := by
  let μ := (signedLaw p).map (fun z : ℤ => (z : Residue p.d))
  have h : μ.map (Equiv.neg _) = μ :=
    symmetric (SamplerLaw.level p) p.d (SamplerLaw.width_eq p)
  have hit := PMFLaws.map_equiv_apply (Equiv.neg _) μ x
  rw [h] at hit
  exact congrArg ENNReal.toReal hit.symm

private theorem pushed {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (g : X → Y) (f : Y → ℝ) :
    mean (fun x => f (g x)) = ∑ y, (((PMF.uniformOfFintype X).map g) y).toReal * f y := by
  simp only [PMF.map_apply, tsum_fintype]
  have h (y : Y) (x : X) (_ : x ∈ Finset.univ) :
      (if y = g x then PMF.uniformOfFintype X x else 0) ≠ ⊤ := by
    split
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top
  simp only [ENNReal.toReal_sum (h _), Finset.sum_mul]
  rw [Finset.sum_comm (γ:=Y)]
  simp [mean,apply_ite ENNReal.toReal,ite_mul,PMF.uniformOfFintype_apply,
    div_eq_inv_mul, Finset.mul_sum]

open private HonestBytes.tuple HonestBytes.tuple_map from SecurityProofs.Correctness.HonestBytes in
theorem slots_law (p : Profile) (d : Domain) [DecidableEq (slots p.n d)]
    (f : (slots p.n d → Residue p.d) → ℝ) :
    mean (fun w : Figure5Expansion.Row p d =>
      f (fun y => (readSlots p d w y : Residue p.d))) =
      ((wordLaw p).iid (slots p.n d)).avg f := by
  let cast := fun k : slots p.n d → ℤ => fun y => (k y : Residue p.d)
  let μ := (signedLaw p).map (fun z : ℤ => (z : Residue p.d))
  have eq : (PMF.uniformOfFintype (Figure5Expansion.Row p d)).map (cast ∘ readSlots p d) =
      HonestBytes.tuple μ p.n d := by
    rw [← PMF.map_comp, ← PMFLaws.uniform_map_equiv (SeededEncryption.bytesEquiv _)]
    rw [show (PMF.uniformOfFintype _).map (SeededEncryption.bytesEquiv _) =
        SeededEncryption.coins (2 * Fintype.card (slots p.n d)) from rfl, ideal_buffer_law]
    exact HonestBytes.tuple_map (signedLaw p) (fun z : ℤ => (z : Residue p.d)) p.n d
  apply (pushed (cast ∘ readSlots p d) f).trans
  rw [eq]
  simp only [HonestBytes.tuple, typed_atom, ENNReal.toReal_prod, Law.avg, Law.iid, wordLaw]
  rfl

theorem enc_law (p : Profile) (f : (EncSlot p.n → Residue p.d) → ℝ) :
    mean (fun w : Buffers p => f (fun y => (readSlots p .enc w.2 y : Residue p.d))) =
      ((wordLaw p).iid (EncSlot p.n)).avg f := by
  rw [mean_prod]
  dsimp only
  rw [mean_const]
  exact @slots_law p .enc (inferInstanceAs (DecidableEq (EncSlot p.n))) f

end
end Frodo.Security.Figure5Matching
