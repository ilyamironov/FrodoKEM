import Selector.GaussianMomentsData
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Two directed moment comparisons for the exact Frodo-640 law

GaussianMomentsData checks the integer inequalities. The theorems here lift
them to real moments of the rounded Gaussian bins, given bin enclosures.
The forward comparison uses only bins of indices at most 16 in absolute value.
The residual comparison includes the support statement on all integers.
-/

namespace Frodo.Security.Gaussian

open Finset
noncomputable section
set_option maxHeartbeats 900000

/-- Guarantees required of the Gaussian bin integrals. -/
structure BinBounds (ψ : ℤ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ ψ k
  lower : ∀ (k : ℤ), k.natAbs ≤ 16 → (lo k.natAbs : ℝ) / 2^80 ≤ ψ k
  upper : ∀ (k : ℤ), k.natAbs ≤ 16 → ψ k ≤ (hi k.natAbs : ℝ) / 2^80
  tail : ∀ (k : ℤ), 13 ≤ k.natAbs → ∀ (d c : ℕ),
    (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49) →
    ψ k ≤ (c : ℝ) / 2^21 * (ψ (k - d) + ψ (k + d))

private theorem den_pos : 0 < (normDen : ℝ) := by norm_num [normDen]

private theorem roundUp (a p q : ℕ) (hq : 0 < q) :
    (p:ℝ)^(a+1) / (q:ℝ)^a ≤ (momentTerm (a+1) p q:ℝ) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (div_le_iff₀' (by positivity : 0 < (q:ℝ)^a)).mpr
  exact_mod_cast (Nat.lt_mul_div_succ (p^(a+1)) (pow_pos hq a)).le

private theorem term_le (a p q : ℕ) (P Q : ℝ)
    (hP : 0 ≤ P) (hq : 0 < q)
    (hpP : P ≤ (p:ℝ) / normDen) (hqQ : (q:ℝ) / normDen ≤ Q) :
    Q * (P / Q)^(a+1) ≤ (momentTerm (a+1) p q:ℝ) / normDen := by
  have hd := den_pos
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hqQ
  have hratio : P / Q ≤ (p:ℝ) / q := by
    have x := div_le_div₀ (by positivity) hpP (by positivity) hqQ
    rwa [div_div_div_cancel_right₀ hd.ne'] at x
  rw [pow_succ', ← mul_assoc, mul_div_cancel₀ _ hQ.ne']
  calc
    _ ≤ (p:ℝ) / normDen * ((p:ℝ) / q)^a :=
      mul_le_mul hpP (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
        (by positivity)
    _ = (p:ℝ)^(a+1) / (q:ℝ)^a / normDen := by
      rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, pow_succ']
    _ ≤ _ := div_le_div_of_nonneg_right (roundUp a p q hq) hd.le

theorem sumTerms_eq (n : ℕ) (f : ℤ → ℕ) :
    (sumTerms f n (2*n+1) : ℝ) =
      ∑ k ∈ Icc (-(n:ℤ)) n, (f k : ℝ) := by
  have aux (m : ℕ) : (sumTerms f n m : ℝ) =
      ∑ i ∈ range m, (f ((i:ℤ)-n) : ℝ) := by
    induction m with
    | zero => simp [sumTerms]
    | succ m ih => rw [sumTerms, Nat.cast_add, ih, sum_range_succ]
  rw [aux]
  apply sum_bij' (fun (i : ℕ) _ => (i:ℤ)-n) (fun k _ => (k+n).toNat)
  · intro i hi; rw [mem_Icc]; rw [mem_range] at hi; omega
  · intro k hk; rw [mem_range]; rw [mem_Icc] at hk; omega
  · intro i _; omega
  · intro k hk; rw [mem_Icc] at hk; omega
  · intro i _; rfl

private theorem sum_le_num (P Q : ℤ → ℝ) (p q : ℤ → ℕ) (n a : ℕ)
    (hP : ∀ k, 0 ≤ P k)
    (hq : ∀ k : ℤ, k.natAbs ≤ n → 0 < q k)
    (hpP : ∀ k : ℤ, k.natAbs ≤ n → P k ≤ (p k:ℝ) / normDen)
    (hqQ : ∀ k : ℤ, k.natAbs ≤ n → (q k:ℝ) / normDen ≤ Q k) :
    ∑ k ∈ Icc (-(n:ℤ)) n, Q k * (P k / Q k)^(a+1) ≤
      (numerator p q n (a+1):ℝ) / normDen := by
  rw [numerator, sumTerms_eq, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro k hk
  rw [mem_Icc] at hk
  have h : k.natAbs ≤ n := by omega
  rw [← div_eq_mul_inv]
  exact term_le a _ _ _ _ (hP k) (hq k h) (hpP k h) (hqQ k h)

theorem frodoMass_nonneg (k : ℤ) : 0 ≤ frodoMass k := by
  unfold frodoMass; positivity

theorem frodoMass_pos (k : ℤ) (hk : k.natAbs ≤ 12) : 0 < frodoMass k := by
  have h : 0 < frodoCount k.natAbs := check_chi ⟨k.natAbs, by omega⟩
  unfold frodoMass; positivity

theorem frodoMass_zero (k : ℤ) (hk : 12 < k.natAbs) : frodoMass k = 0 := by
  unfold frodoMass frodoCount
  rw [List.getElem?_eq_none (by simp; omega)]
  norm_num

theorem shifted_nonneg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (j : ℕ) (m : Bool)
    (k : ℤ) : 0 ≤ shifted f j m k := by
  have := hf k
  have := hf (k-1)
  have := hf (k+1)
  have := hf (k-2)
  have := hf (k+2)
  unfold shifted
  positivity

theorem shifted_zero (j : ℕ) (k : ℤ) (hk : 14 < k.natAbs) :
    shifted frodoMass j false k = 0 := by
  simp [shifted, frodoMass_zero k (by omega),
    frodoMass_zero (k-1) (by omega), frodoMass_zero (k+1) (by omega),
    frodoMass_zero (k-2) (by omega), frodoMass_zero (k+2) (by omega)]


private theorem shiftedFrodo_eq (j : ℕ) (k : ℤ) :
    shifted frodoMass j false k = (shiftedFrodoNum j k:ℝ) / normDen := by
  unfold shifted frodoMass shiftedFrodoNum shiftedNum normDen
  push_cast
  ring

private theorem shiftedGauss_le {ψ : ℤ → ℝ} (hb : BinBounds ψ)
    (j : ℕ) (k : ℤ) (hk : k.natAbs ≤ 14) :
    (shiftedGaussNum j k:ℝ) / normDen ≤ shifted ψ j true k := by
  unfold shifted
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hb.lower k (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_right (add_le_add (hb.lower (k-1) (by omega))
      (hb.lower (k+1) (by omega))) (by positivity)))
    (mul_le_mul_of_nonneg_right (add_le_add (hb.lower (k-2) (by omega))
      (hb.lower (k+2) (by omega))) (by positivity)))
  apply le_of_eq
  unfold shiftedGaussNum shiftedNum normDen
  push_cast
  ring

private theorem shiftedGaussNum_pos (j : Fin 10) (k : ℤ) (hk : k.natAbs ≤ 14) :
    0 < shiftedGaussNum j k := by
  have hc := (check_shift j true).1
  have hl : 0 < lo k.natAbs := check_lo ⟨k.natAbs, by omega⟩
  unfold shiftedGaussNum shiftedNum
  positivity

theorem shifted_pos {ψ : ℤ → ℝ} (hb : BinBounds ψ) (j : Fin 10) (k : ℤ)
    (hk : k.natAbs ≤ 14) : 0 < shifted ψ j true k := by
  apply lt_of_lt_of_le _ (shiftedGauss_le hb j k hk)
  have := shiftedGaussNum_pos j k hk
  have := den_pos
  positivity

theorem forward_moment {ψ : ℤ → ℝ} (hb : BinBounds ψ) (j : Fin 10) :
    ∑ k ∈ Icc (-14:ℤ) 14, shifted ψ j true k *
        (shifted frodoMass j false k / shifted ψ j true k)^2048 ≤ (53:ℝ)/50 := by
  refine le_trans (sum_le_num _ _ _ _ 14 2047
    (shifted_nonneg frodoMass_nonneg j false)
    (shiftedGaussNum_pos j) (fun k _ => (shiftedFrodo_eq j k).le)
    (shiftedGauss_le hb j)) ?_
  exact (div_le_div_iff₀ den_pos (by norm_num : (0:ℝ) < 50)).mpr
    (by exact_mod_cast check_forward j)


private theorem lo_le {ψ : ℤ → ℝ} (hb : BinBounds ψ) (k : ℤ) :
    (lo k.natAbs : ℝ) / 2^80 ≤ ψ k := by
  by_cases hk : k.natAbs ≤ 16
  · exact hb.lower _ hk
  have beyond : ∀ n : ℕ, 16 < n → lo n = 0 := by
    intro n hn
    rw [show n = (n - 17) + 17 by omega]
    rfl
  rw [beyond _ (by omega), Nat.cast_zero, zero_div]
  exact hb.nonneg _

private theorem sub_le_cast (a b : ℕ) : (a:ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · exact le_trans (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))) (by positivity)

private theorem residual_le {ψ : ℤ → ℝ} (hb : BinBounds ψ)
    (d c : ℕ) (k : ℤ) (hk : k.natAbs ≤ 12) :
    residual ψ d ((c:ℝ) / 2^21) k ≤ (residualNum d c k:ℝ) / normDen := by
  apply max_le _ (by have := den_pos; positivity)
  refine le_trans (sub_le_sub (hb.upper k (by omega))
    (mul_le_mul_of_nonneg_left (add_le_add (lo_le hb (k-d)) (lo_le hb (k+d))) (by positivity))) ?_
  unfold residualNum normDen
  rw [Nat.cast_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_cast _ _) (by positivity)) (by positivity))
  apply le_of_eq
  push_cast
  ring

theorem residual_zero {ψ : ℤ → ℝ} (hb : BinBounds ψ) (d c : ℕ)
    (hd : (d = 11 ∧ c = 110) ∨ (d = 13 ∧ c = 49))
    (k : ℤ) (hk : 12 < k.natAbs) : residual ψ d ((c:ℝ)/2^21) k = 0 :=
  max_eq_right (sub_nonpos.mpr (hb.tail k hk d c hd))

private theorem frodoNum_pos (k : ℤ) (hk : k.natAbs ≤ 12) : 0 < frodoNum k := by
  have h : 0 < frodoCount k.natAbs := check_chi ⟨k.natAbs, by omega⟩
  unfold frodoNum
  positivity

private theorem frodoNum_eq (k : ℤ) : (frodoNum k:ℝ) / normDen = frodoMass k := by
  unfold frodoNum normDen frodoMass
  push_cast
  ring

def revMoment (d c a : ℕ) : ℝ := (revNum d c a:ℝ) / normDen

theorem revMoment_nn (d c a : ℕ) : 0 ≤ revMoment d c a := by
  have := den_pos
  unfold revMoment
  positivity

theorem reverse_moment {ψ : ℤ → ℝ} (hb : BinBounds ψ) (d c a : ℕ) :
    ∑ k ∈ Icc (-12:ℤ) 12, frodoMass k *
      (residual ψ d ((c:ℝ)/2^21) k / frodoMass k)^(a+1) ≤ revMoment d c (a+1) := by
  exact sum_le_num _ _ _ _ 12 a (fun _ => le_max_right _ _)
    frodoNum_pos (residual_le hb d c) (fun k _ => (frodoNum_eq k).le)

theorem reverse_power_11 : (2:ℝ)^32 * revMoment 11 110 1024 ^1280 ≤ 1^1024 := by
  have hd := den_pos
  unfold revMoment
  rw [div_pow, ← mul_div_assoc, one_pow, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast check_reverse_11

theorem reverse_power_13 : (2:ℝ)^32 * revMoment 13 49 50 ^1280 ≤ (43/25:ℝ)^50 := by
  have hd := den_pos
  unfold revMoment
  rw [div_pow, ← mul_div_assoc, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast check_reverse_13


theorem frodoMass_hasSum : HasSum frodoMass 1 := by
  have hsum : (∑ k ∈ Icc (-12:ℤ) 12, frodoMass k) = 1 := by
    have e : sumTerms (fun k => frodoCount k.natAbs) 12 25 = 65536 := by decide +kernel
    have e' := sumTerms_eq 12 (fun k => frodoCount k.natAbs)
    rw [show 2 * 12 + 1 = 25 by rfl, e] at e'
    norm_num only [Nat.cast_ofNat] at e'
    simp only [frodoMass, div_eq_mul_inv, ← sum_mul, ← e']
    norm_num
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro k hk
  rw [mem_Icc] at hk
  exact frodoMass_zero _ (by omega)

theorem shifted_hasSum {f : ℤ → ℝ} (hf : HasSum f 1)
    (j : Fin 10) (m : Bool) : HasSum (shifted f j m) 1 := by
  have hp (b : ℤ) : HasSum (fun k => f (k-b) + f (k+b)) (1+1) :=
    ((Equiv.subRight b).hasSum_iff.mpr hf).add ((Equiv.addRight b).hasSum_iff.mpr hf)
  have eq : (middleCount j m : ℝ) + 2 * leftCount j m + 2 * rightCount j m = 2^24 := by
    exact_mod_cast (check_shift j m).2
  have h := ((hf.mul_right (middleCount j m / (2:ℝ)^24)).add
    ((hp 1).mul_right (leftCount j m / (2:ℝ)^24))).add
    ((hp 2).mul_right (rightCount j m / (2:ℝ)^24))
  rw [one_mul, one_add_one_eq_two, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    ← add_div, eq, div_self (by positivity)] at h
  exact h

end
end Frodo.Security.Gaussian
