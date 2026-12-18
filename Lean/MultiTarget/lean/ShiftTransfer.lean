import ShiftProfiles
import CoherentAccess
import Selector.CertPrice

/-! Shared expansion costs for the one-shift bounds at 2^32 users.
Only the 640 row needs a fresh maximum sharper than the union bound. -/
namespace GHS25.Selector.OneShift
open Frodo.KEM (Profile)
open Frodo.Security
open Figure5Expansion (table4)
open SeedOnly.Wire (FreshMax freshMax_union coherentCorrection)
noncomputable section
set_option exponentiation.threshold 512

/-- Encode the user index in base 256 at the standard seed length. -/
def room (p : Profile) (std : p.variant = .standard) : Fin (2^32) ↪ Figure5Profile.Seed p := by
  have fit : 2^32 ≤ 256^p.seedSEBytes := by
    cases h : p.level <;> norm_num [Profile.seedSEBytes, Profile.secBytes, Profile.b, h, std]
  exact (Fin.castLEEmb fit).trans
    (finFunctionFinEquiv.symm.trans (SeededEncryption.bytesEquiv p.seedSEBytes)).toEmbedding

/-- Bound on the expected maximum of the independent user rates. -/
def freshCeil (p : Profile) : ℝ :=
  if p.level = .l640 then 31/32/2^113 else 2^32 * table4 p

theorem freshMax_of_ne640 (p : Profile) (h : p.level ≠ .l640) :
    FreshMax p (2^32) (freshCeil p) := by
  have users : ((2^32 : ℕ) : ℝ) = 2^32 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [freshCeil, ite_eq_right h, ← users]
  exact freshMax_union p (2^32)

theorem freshMax_of_640 (p : Profile)
    (h640 : p.level = .l640 → FreshMax p (2^32) (31/32/2^113)) :
    FreshMax p (2^32) (freshCeil p) := by
  by_cases h : p.level = .l640
  · rw [freshCeil, ite_eq_left h]
    exact h640 h
  · exact freshMax_of_ne640 p h

/-- The weakest Table 4 row suffices even for the larger profiles,
since their seed spaces grow faster than the transfer precision. -/
private theorem table_le (p : Profile) : table4 p ≤ 1/2^138 := by
  rw [table4, one_div, ← Real.rpow_natCast (2:ℝ) 138, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  cases h : p.level <;> norm_num [SamplerLaw.level, h, FailureBounds.failureTenths]

/-- Use the exact cap in the quadratic term, then square only after
subtracting the key-table contribution from the available budget. -/
theorem quantum_transfer_le (p : Profile) (std : p.variant = .standard)
    (b : ℕ) (hb : b ≤ 2^96 + 3*2^64) :
    coherentCorrection p (2^32) b (freshCeil p) ≤ transferCeil p := by
  let R : ℝ := Fintype.card (Figure5Profile.Seed p)
  let B : ℝ := if p.level = .l640 then 31/32/2^113 else 2^32 * (1/2^138)
  have ht := table_le p
  have hB : freshCeil p ≤ B := by
    unfold freshCeil B
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left ht (by positivity)
  have nB : 0 ≤ B := by unfold B; split <;> positivity
  have pos : (0:ℝ) ≤ 2^32 - 1 := by norm_num
  have hb' : (b:ℝ) ≤ 2^96 + 3*2^64 := by exact_mod_cast hb
  unfold coherentCorrection
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ B * (2^32 * (2^32 - 1) / 2 / R + 4 * (2^96 + 3*2^64)^2 * 2^32 / R) +
        Real.sqrt (2^32 * (1/2^138) / R) := by gcongr
    _ ≤ _ := by
      rw [← le_sub_iff_add_le', Real.sqrt_le_iff]
      cases h : p.level <;>
        norm_num [B, R, transferCeil, Figure5Profile.Seed, Figure5ExpansionAtom.byte_card,
          Profile.seedSEBytes, Profile.secBytes, Profile.b, h, std]

/-- For the union-bound rows the coherent correction dominates the
classical cost. For 640 use the sharper classical estimate directly. -/
theorem classical_transfer_le (p : Profile) (std : p.variant = .standard)
    (b : ℕ) (hb : b ≤ 2^96 + 3*2^64) :
    Figure5Matching.transferCost p (2^32) (2^64) (2^64) b ≤ transferCeil p := by
  by_cases h : p.level = .l640
  · exact (Figure5Matching.transfer640_le p h std _ _ _ b rfl rfl rfl hb).trans
      (by norm_num [transferCeil, h])
  refine le_trans ?_ (quantum_transfer_le p std b hb)
  unfold Figure5Matching.transferCost ClassicalAccess.correction coherentCorrection
  simp only [freshCeil, ite_eq_right h, Nat.cast_pow, Nat.cast_ofNat]
  have sq : (b:ℝ) ≤ 4 * (b:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by unfold table4; positivity)) (min_le_left _ _)
  gcongr

end
end GHS25.Selector.OneShift
