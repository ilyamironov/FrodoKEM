import Selector.Decode
import Selector.FigureKeyLawSlots

/-! Center the Figure 5 word law and evaluate expectations on the signed
Table 3 entries, without enumerating the entire residue ring. -/
open Frodo.Algebraic
open Frodo.KEM (Profile)
open Frodo.Security.Figure5Matching (wordLaw)
open Frodo.Security.Spreadness (weights halfWeights tableLaw)
open Frodo.Security.SamplerLaw (Index level signed)

namespace GHS25.Selector.OneShift
open Shift Shift.Frodo
noncomputable section

/-- Centered representative, with the half-modulus tie taken negative. -/
def liftWord (p : Profile) (a : Residue p.d) : ℤ :=
  if 2 * a.val < 2 ^ p.d then (a.val : ℤ) else (a.val : ℤ) - ((2 ^ p.d : ℕ) : ℤ)

def radiusWord (p : Profile) : ℕ :=
  match p.level with
  | .l640 => 12
  | .l976 => 10
  | .l1344 => 6

theorem b_lt_d (p : Profile) : p.b < p.d := by
  cases h : p.level <;> simp [Profile.b, Profile.d, h]

theorem threshold_word (p : Profile) :
    threshold p.d p.b = if p.level = .l1344 then 2048 else 4096 := by
  cases h : p.level <;> norm_num [threshold, Profile.b, Profile.d, h]

theorem lift_cast (p : Profile) (a : Residue p.d) : (liftWord p a : Residue p.d) = a := by
  unfold liftWord
  split
  · simp
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin.natCast_self, sub_zero]
    simp

/-- Reduction modulo the word modulus loses no information in the table range. -/
theorem lift_small (p : Profile) (z : ℤ) (hz : z.natAbs ≤ radiusWord p) :
    liftWord p (z : Residue p.d) = z := by
  have hr : 2 * radiusWord p < 2 ^ p.d := by
    cases h : p.level <;> norm_num [radiusWord, Profile.d, h]
  unfold liftWord
  rw [Fin.val_intCast]
  by_cases h : 0 ≤ z
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left (by omega)]
    omega
  · have he : z % ((2 ^ p.d : ℕ) : ℤ) = z + ((2 ^ p.d : ℕ) : ℤ) := by
      let q : ℤ := (2 ^ p.d : ℕ)
      calc
        z % q = (z + q) % q := by rw [Int.add_emod]; simp
        _ = z + q := Int.emod_eq_of_lt (by unfold q; omega) (by omega)
    rw [he, ite_eq_right (by omega)]
    omega

private theorem signed_bound (p : Profile) (i : Index p) :
    (signed (level p) i).natAbs ≤ radiusWord p := by
  have shape : (halfWeights (level p)).length - 1 = radiusWord p ∧
      (weights (level p)).length = 2 * radiusWord p + 1 := by
    obtain ⟨l, v, g⟩ := p
    cases l <;> exact ⟨rfl, rfl⟩
  have hi := i.isLt
  unfold signed
  omega

theorem lift_signed (p : Profile) (i : Index p) :
    liftWord p (signed (level p) i : Residue p.d) = signed (level p) i :=
  lift_small p _ (signed_bound p i)

/-- The actual sampler weights, pushed forward by the signed residue cast. -/
theorem wordLaw_mass (p : Profile) (a : Residue p.d) :
    (wordLaw p).mass a = ∑ i : Index p, if a = (signed (level p) i : Residue p.d)
      then ((weights (level p)).get i : ℝ) / 65536 else 0 := by
  change (((tableLaw (level p)).map (signed (level p))).map
    (fun z : ℤ => (z : Residue p.d)) a).toReal = _
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : a = (signed (level p) i : Residue p.d)
    · simp [h, tableLaw, ENNReal.toReal_div]
    · simp [h]
  · intro i _
    split <;> simp [PMF.apply_ne_top]

private theorem on_table (p : Profile) (a : Residue p.d) (ha : (wordLaw p).mass a ≠ 0) :
    ∃ i : Index p, a = (signed (level p) i : Residue p.d) := by
  by_contra! h
  exact ha (by simp [wordLaw_mass, h])

theorem lift_bound (p : Profile) (a : Residue p.d) (ha : (wordLaw p).mass a ≠ 0) :
    (liftWord p a).natAbs ≤ radiusWord p := by
  obtain ⟨i, rfl⟩ := on_table p a ha
  rw [lift_signed]
  exact signed_bound p i

theorem lift_odd (p : Profile) (a : Residue p.d) (ha : (wordLaw p).mass a ≠ 0) :
    liftWord p (-a) = -liftWord p a := by
  have he := lift_small p (-liftWord p a) (by simpa using lift_bound p a ha)
  rw [Int.cast_neg, lift_cast] at he
  exact he

/-- Only 25, 21 or 13 terms, in order from the negative to the positive endpoint. -/
theorem wordLaw_avg (p : Profile) (f : Residue p.d → ℝ) :
    (wordLaw p).avg f = ∑ i : Index p,
      ((weights (level p)).get i : ℝ) / 65536 * f (signed (level p) i : Residue p.d) := by
  simp only [Law.avg, wordLaw_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem wordLaw_avg_lift (p : Profile) (f : ℤ → ℝ) :
    (wordLaw p).avg (fun a => f (liftWord p a)) = ∑ i : Index p,
      ((weights (level p)).get i : ℝ) / 65536 * f (signed (level p) i) := by
  rw [wordLaw_avg]
  simp only [lift_signed]

end
end GHS25.Selector.OneShift
