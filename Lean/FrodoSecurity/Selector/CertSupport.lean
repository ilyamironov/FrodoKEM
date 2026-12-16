import Selector.CertParams
import Selector.Frodo

/-! The Table 3 law seen by the byte-level selector. The 25 signed
outcomes from −12 to 12 have distinct residues modulo 32768. -/
namespace Frodo.Security.Figure5Matching.Cert640
open Spreadness
open scoped ENNReal GHS25.Selector.Shift.Frodo
noncomputable section

/-- Centered representatives in [-16384, 16384). -/
def lift (a : X) : ℤ :=
  if a.val < 16384 then a.val else (a.val : ℤ) - 32768

theorem lift_cast (a : X) : (lift a : X) = a := by
  have z : (32768 : X) = 0 := by decide
  unfold lift
  split <;> simp [z, Fin.cast_val_eq_self]

theorem lift_ix (i : ℕ) (hi : i < 25) : lift (ix i : X) = ix i := by
  have small : ∀ j : Fin 25, lift (ix j.val : X) = ix j.val := by decide
  exact small ⟨i,hi⟩

private theorem atom (a : X) : χ.mass a = (errorLaw .l640 a).toReal := by
  rw [← FailureIntegral.noise_cast]
  rfl

private theorem residue_ix (i : Fin (weights .l640).length) :
    residue .l640 i = (ix i.val : X) := by
  apply Fin.ext
  revert i
  decide

theorem mass_ix (i : ℕ) (hi : i < 25) :
    χ.mass (ix i : X) = (cnt (ix i).natAbs : ℝ) / 65536 := by
  let j : Fin (weights .l640).length := ⟨i,hi⟩
  have eq : (weights .l640).get j = cnt (ix i).natAbs := by
    exact (show ∀ k : Fin (weights .l640).length,
      (weights .l640).get k = cnt (ix k.val).natAbs by decide) j
  rw [atom, ← show residue .l640 j = (ix i : X) from residue_ix j,
    errorLaw, PMF.map_apply, tsum_fintype]
  simp only [Function.Injective.eq_iff (residue_injective .l640), Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change (((weights .l640).get j : ℝ≥0∞) / 65536).toReal = _
  rw [eq, ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- A shift may take a signed index outside the support. The lower
bound still holds, even for indices that wrap modulo 32768. -/
theorem cnt_le_mass (z : ℤ) : (cnt z.natAbs : ℝ) / 65536 ≤ χ.mass (z : X) := by
  by_cases h : z.natAbs < 13
  · have hi : (z + 12).toNat < 25 := by omega
    have eq : ix (z + 12).toNat = z := by unfold ix; omega
    simpa only [eq] using (mass_ix _ hi).ge
  · have out : cnt z.natAbs = 0 := by
      unfold cnt
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    simpa only [out, Nat.cast_zero, zero_div] using χ.nonneg (z : X)

theorem mass_ne (a : X) (h : χ.mass a ≠ 0) :
    ∃ i : ℕ, i < 25 ∧ (ix i : X) = a := by
  have hm : a ∈ (errorLaw .l640).support := by
    rw [atom] at h
    exact fun z => h (by rw [z, ENNReal.toReal_zero])
  rw [errorLaw, PMF.support_map] at hm
  obtain ⟨i,_,eq⟩ := hm
  exact ⟨i.val, i.isLt, (residue_ix i).symm.trans eq⟩

theorem lift_odd (a : X) (h : χ.mass a ≠ 0) : lift (-a) = -lift a := by
  obtain ⟨i,hi,rfl⟩ := mass_ne a h
  have opp : ix (24-i) = -ix i := by unfold ix; omega
  rw [lift_ix i hi, ← Int.cast_neg, ← opp, lift_ix _ (by omega)]

theorem sum_support {Y : Type} [AddCommMonoid Y] (f : X → Y)
    (hf : ∀ a, χ.mass a = 0 → f a = 0) :
    (∑ a, f a) = ∑ i ∈ Finset.range 25, f (ix i : X) := by
  let r := fun i : ℕ => (ix i : X)
  have inj : Set.InjOn r ↑(Finset.range 25) := by
    intro i hi j hj eq
    have he := congrArg lift eq
    rw [show r i = (ix i : X) from rfl, show r j = (ix j : X) from rfl,
      lift_ix i (Finset.mem_range.mp hi), lift_ix j (Finset.mem_range.mp hj)] at he
    unfold ix at he
    omega
  rw [← Finset.sum_image (f:=f) inj]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ out
  apply hf
  by_contra h
  obtain ⟨i,hi,eq⟩ := mass_ne a h
  exact out (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,eq⟩)

end
end Frodo.Security.Figure5Matching.Cert640
