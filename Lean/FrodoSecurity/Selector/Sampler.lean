import Selector.Frodo
import SecurityProofs.Correctness.FailureIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Frodo Table 3 laws in the selection proof

Here the coefficient distribution comes from the repository's exact
word-sampler proof. Centering is odd on its support. The exceptional
residue at half the modulus does not occur in the table.
-/

open Frodo.Security Frodo.Algebraic Frodo.Security.Spreadness
open scoped ENNReal
noncomputable section
namespace GHS25.Selector.Shift.Frodo.Sampler

/-- Table 3 with real masses, exactly as required by the public tests. -/
def law (l : Level) : Law (Residue (width l)) where
  mass a := (errorLaw l a).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have h := PMF.tsum_coe (errorLaw l)
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top (errorLaw l) a),
        h, ENNReal.toReal_one]

/-- The sampler pushforward agrees with the same residues used by
the modular decoder. -/
theorem from_words (p : _root_.Frodo.KEM.Profile) :
    SamplerLaw.uniformWord.map
      (fun x => (_root_.Frodo.Ietf.Sample p x : Residue (width (SamplerLaw.level p)))) =
      errorLaw (SamplerLaw.level p) := by
  let l := SamplerLaw.level p
  let f := Int.castRingHom (RingElt l)
  change SamplerLaw.uniformWord.map (f ∘ _root_.Frodo.Ietf.Sample p) = _
  rw [← PMF.map_comp, SamplerLaw.sample_law]
  exact FailureIntegral.noise_cast l

theorem width_lt (l : Level) : FailureLaw.messageBits l < width l := by
  cases l <;> decide

theorem symmetric (l : Level) (a : Residue (width l)) :
    (law l).mass (-a) = (law l).mass a := by
  have he := congrArg (fun p : PMF (RingElt l) => p a) (FailureLaw.table_symmetry l)
  change PMF.map Neg.neg (errorLaw l) a = _ at he
  rw [PMF.map_apply, tsum_eq_single (-a)] at he
  · split at he
    · exact congrArg ENNReal.toReal he
    · rename_i hn
      exact (hn (neg_neg a).symm).elim
  · intro b hb
    exact ite_eq_right (fun h => hb ((neg_eq_iff_eq_neg.mpr h).symm))

def center (l : Level) (a : Residue (width l)) : ℤ :=
  if 2 * a.val ≤ 2 ^ width l then (a.val : ℤ)
  else (a.val : ℤ) - ((2 ^ width l : ℕ) : ℤ)

theorem lift (l : Level) (a : Residue (width l)) :
    (center l a : Residue (width l)) = a := by
  unfold center
  split
  · simp
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin.natCast_self, sub_zero]
    simp

theorem odd (l : Level) (a : Residue (width l)) (ha : (law l).mass a ≠ 0) :
    center l (-a) = -center l a := by
  have hs : a ∈ (errorLaw l).support := by
    rw [PMF.mem_support_iff]
    exact fun he => ha (by change (errorLaw l a).toReal = 0; rw [he, ENNReal.toReal_zero])
  rw [errorLaw, PMF.support_map] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  clear ha hi
  revert i
  cases l <;> decide

/-- Sample a coefficient from a single raw XOF word. -/
def sample (p : _root_.Frodo.KEM.Profile) (x : Fin 65536) :
    Residue (width (SamplerLaw.level p)) :=
  (_root_.Frodo.Ietf.Sample p (BitVec.ofFin x) : Residue (width (SamplerLaw.level p)))

theorem uniform_sample (p : _root_.Frodo.KEM.Profile)
    (a : Residue (width (SamplerLaw.level p))) :
    (Law.uniform (Fin 65536)).avg (fun x => if sample p x = a then 1 else 0) =
      (law (SamplerLaw.level p)).mass a := by
  have hp : (PMF.uniformOfFintype (Fin 65536)).map (sample p) =
      errorLaw (SamplerLaw.level p) := by
    have he := from_words p
    rw [SamplerLaw.uniformWord, PMF.map_comp] at he
    exact he
  change _ = (errorLaw (SamplerLaw.level p) a).toReal
  rw [← hp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : sample p x = a
    · simp [hx, Law.uniform]
    · simp [hx, Ne.symm hx]
  · intro x _
    split <;> simp

/-- A certificate for any of the three profiles. Its remaining numerical
inputs are the shift distributions, the scalar moment and root checks,
and the parameters of the finite grid. -/
def certificate (l : Level) (u : ℝ) {L α : ℕ} {z : ℝ}
    (active : Finset (Fin L)) (shifts : Fin L → Law (Residue (width l)))
    (U norm : Fin L → ℝ)
    (grid : 0 < L) (tilt : 1 < z) (order : 1 ≤ α)
    (positive : ∀ j ∈ active, 0 < (shifts j).mass 0)
    (Upos : ∀ j ∈ active, 0 < U j) (npos : ∀ j ∈ active, 0 ≤ norm j)
    (root : ∀ j ∈ active, u ≤ U j ^ α)
    (moment : ∀ j ∈ active, let ρ := conv (law l).mass (shifts j).mass
                             let m := Envelope.mark (law l).mass (center l) z (Envelope.root L) j
                             (∑ a, ρ a * ((law l).mass a * m a / ρ a) ^ α) ≤ norm j ^ α) :
    Certificate (law l) u (FailureLaw.messageBits l) L where
  width := width_lt l
  symm := symmetric l
  v := center l
  lift := lift l
  odd := odd l
  grid := grid
  z := z
  tilt := tilt
  active := active
  shifts := shifts
  α := α
  U := U
  norm := norm
  positive := positive
  order := order
  Upos := Upos
  npos := npos
  root := root
  moment := moment

/-- One scalar expectation per frequency. The likelihood ratio has zero
numerator wherever the denominator vanishes. -/
def scalarMoment (l : Level) (z : ℝ) (α : ℕ) {L : ℕ}
    (j : Fin L) (D : Law (Residue (width l))) : ℝ :=
  let ρ := conv (law l).mass D.mass
  let m := Envelope.mark (law l).mass (center l) z (Envelope.root L) j
  ∑ a, ρ a * ((law l).mass a * m a / ρ a) ^ α

theorem scalarMoment_nonneg (l : Level) (z : ℝ) (α : ℕ) {L : ℕ}
    (j : Fin L) (D : Law (Residue (width l))) :
    0 ≤ scalarMoment l z α j D := by
  unfold scalarMoment
  apply Finset.sum_nonneg
  intro a _
  have h := conv_nonneg (law l) D a
  exact mul_nonneg h (pow_nonneg (div_nonneg (mul_nonneg ((law l).nonneg a)
    (Envelope.mark_nonneg (law l).mass (center l) z _ j a)) h) α)

/-- The exact symbolic bound requires no numerical moment or root
certificates. The tilt, shift laws and active frequencies are free choices.
The positive mass at zero keeps the shifted law positive on the support
of the base distribution. -/
def exactCertificate (l : Level) {u z : ℝ} {L α : ℕ}
    (active : Finset (Fin L)) (shifts : Fin L → Law (Residue (width l)))
    (hu : 0 < u) (grid : 0 < L) (tilt : 1 < z) (order : 1 ≤ α)
    (positive : ∀ j ∈ active, 0 < (shifts j).mass 0) :
    Certificate (law l) u (FailureLaw.messageBits l) L :=
  certificate l u active shifts (fun _ => u ^ (α⁻¹ : ℝ))
    (fun j => scalarMoment l z α j (shifts j) ^ (α⁻¹ : ℝ))
    grid tilt order positive
    (fun _ _ => Real.rpow_pos_of_pos hu _)
    (fun j _ => Real.rpow_nonneg (scalarMoment_nonneg l z α j (shifts j)) _)
    (fun _ _ => (Real.rpow_inv_natCast_pow hu.le (Nat.ne_of_gt order)).symm.le)
    (fun j _ => (Real.rpow_inv_natCast_pow
      (scalarMoment_nonneg l z α j (shifts j)) (Nat.ne_of_gt order)).symm.le)

end GHS25.Selector.Shift.Frodo.Sampler
end
