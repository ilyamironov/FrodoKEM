import Selector.CertProof
import Selector.FigureSelection

/-! Standard FrodoKEM-640 with the exact IETF sampler. The numerical
input to the selector theorem is now discharged for both generators. -/
namespace Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 900000

open GHS25.Selector.Shift.Frodo (Certificate)

/-- Reading one uniform IETF word and reducing the signed sample modulo
the profile modulus gives exactly the law used by the certificate. -/
theorem sampler_wordLaw (p : Profile) (a : Frodo.Algebraic.Residue p.d) :
    (wordLaw p).mass a =
      ((SamplerLaw.uniformWord.map (Frodo.Ietf.Sample p)).map
        (fun z : ℤ => (z : Frodo.Algebraic.Residue p.d)) a).toReal := by
  rw [SamplerLaw.sample_law]
  rfl

private def atCount (v : ℝ) (h : v = ((2^32 : ℕ):ℝ)) :
    Certificate Cert640.χ v 2 Cert640.grid :=
  h.symm ▸ Cert640.certificate

private theorem atCount_margin (v : ℝ) (h : v = ((2^32 : ℕ):ℝ)) :
    ((atCount v h).estimate 640).delta + 1/2^162 ≤
      1/(2:ℝ)^(138.352:ℝ) := by
  subst v
  exact Cert640.delta_margin

private theorem count_eq (u : ℕ) (hu : u = 2^32) :
    (Fintype.card (Fin u) : ℝ) = ((2^32 : ℕ):ℝ) := by rw [Fintype.card_fin, hu]

/-- The certificate uses only the coefficient distribution, dimension
and message width. AES and SHAKE give the same sampler. -/
def frequency640 (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u : ℕ) (hu : u = 2^32) :
    FrequencyData p u Cert640.grid := by
  obtain ⟨l,v,g⟩ := p
  change l = _ at level
  change v = _ at variant
  subst l v
  cases g <;> exact atCount _ (count_eq u hu)

theorem frequency640_margin (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u : ℕ) (hu : u = 2^32) :
    ((frequency640 p level variant u hu).estimate p.n).delta + 1/2^162 ≤
      1/(2:ℝ)^(138.352:ℝ) := by
  obtain ⟨l,v,g⟩ := p
  change l = _ at level
  change v = _ at variant
  subst l v
  cases g <;> exact atCount_margin _ (count_eq u hu)

theorem frequency640_le (p : Profile) (level : p.level = .l640)
    (variant : p.variant = .standard) (u : ℕ) (hu : u = 2^32) :
    ((frequency640 p level variant u hu).estimate p.n).delta ≤ 1/(2:ℝ)^(138.352:ℝ) :=
  (le_add_of_nonneg_right (by positivity)).trans (frequency640_margin p level variant u hu)

end
end Frodo.Security.Figure5Matching
