import SignedBits
import PublicTest
import SeedLift
import Selector.DuplicateQuantum

/-! Standard FrodoKEM-640. This file rounds every term of the full bound
    toward larger probabilities. The two input hypotheses on the expected
    worst-user failure rate are kept separate. -/
namespace Frodo.Security.SeedOnly.Wire.Bits640
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Rewind
open Frodo.KEM (Profile)
open GHS5 (failurePrice jointPrice)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 6500

private def gap (b : ℝ) :=
  (3*2^32 * (2 * (1414214/10^6) * b) +
    2^32 * (2*(1/2^128) + 2*(1/2^127)))^2

private theorem failed (δ b T : ℝ) (hd : Real.sqrt δ ≤ b) (ht : T ≤ 1000001/10^6) :
    failurePrice (3 * 2^32) (2^32) δ (1/(2:ℝ)^256) T ≤ gap b := by
  have rt : Real.sqrt (T*(1/2^256)) ≤ 1/2^127 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by norm_num)
  have re : Real.sqrt ((1:ℝ)/2^256) ≤ 1/2^128 := by rw [Real.sqrt_le_iff]; norm_num
  have r2 : Real.sqrt 2 ≤ 1414214/10^6 := by rw [Real.sqrt_le_iff]; norm_num
  unfold failurePrice gap
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  gcongr <;> norm_num [Real.sqrt_le_iff]

private theorem joint (T : ℝ) (tn : 0 ≤ T) (ht : T ≤ 1000001/10^6) :
    jointPrice (1/(2:ℝ)^256) (3*2^32) (2^32) T ≤ 1/2^70 := by
  have re : Real.sqrt ((1:ℝ)/2^256) ≤ 1/2^128 := by rw [Real.sqrt_le_iff]; norm_num
  have r2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  rw [GHS5.jointPrice_eq]
  push_cast
  apply le_trans (b := (8:ℝ)*(3*2^32*2^16 + 2^32*(1000001/10^6+2*2))*(1/2^128))
  · gcongr <;> norm_num [Real.sqrt_le_iff]
  · norm_num

private theorem read (p : Profile) (u c Q : ℕ) (hu : u = 2^32) (hc : c = 2^64)
    (hQ : Q = 3*2^32)
    (hm : Fintype.card (Field p) = 2^128) (hs : Fintype.card (Salt p) = 2^256)
    (hr : Fintype.card (Seed p) = 2^256) :
    seedCost u c (Field p) (Salt p) (Seed p) Q ≤ 1/2^70 := by
  simp only [seedCost,hm,hs,hr,GHS5.Slot,Fintype.card_prod,Fintype.card_fin,hu,hc,hQ,
    Real.sqrt_le_iff]
  norm_num

private theorem paired (p : Profile) (u c : ℕ) (hu : u = 2^32) (hc : c = 2^64)
    (hm : Fintype.card (Field p) = 2^128) (hs : Fintype.card (Salt p) = 2^256) :
    Transport.collision u c (Field p) (Salt p) ≤ 1/2^70 := by
  simp only [Transport.collision,hm,hs,GHS5.Slot,Fintype.card_prod,Fintype.card_fin,hu,hc,
    Nat.choose_two_right]
  norm_num

private theorem screen (p : Profile) (base : Ietf.Primitives) (u : ℕ) (hu : u = 2^32)
    (hm : Fintype.card (Field p) = 2^128) (hr : 8*p.seedSEBytes = 256)
    (he : exceptionBits p = 9600) :
    duplicateKeyMass p base u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
      1/(2:ℝ)^exceptionBits p ≤ 1/2^64 := by
  have x := (duplicateKeyMass_32_lt p base u hu).le
  rw [hr] at x
  have y : (1:ℝ)/2^exceptionBits p ≤ 1/2^256 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by rw [he]; decide))
  apply (add_le_add (add_le_add x le_rfl) y).trans
  rw [hm,hu,Nat.choose_two_right]
  norm_num

private def overhead (b : ℝ) :=
  (1:ℝ)/2^64 + 2*(gap b + 1/2^70 + (1/2^70+1/2^70))

private def onceFee : ℝ := 32*(2^34)^2*(1000001/10^6)/2^128
private def ampFee : ℝ := 64*((4*185364^2-1)/3)*(2^34)*(1000001/10^6)/2^128

private theorem testing (p : Profile) (u c Q d L : ℕ) (hL : 1 ≤ L) (P : Public.Mode → ℝ)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32) (hle : L = 185364)
    (hm : Fintype.card (Field p) = 2^128) (hs : Fintype.card (Salt p) = 2^256) :
    Transport.price u c (Field p) (Salt p) (Q+d) L hL P ≤
      min (2^35 * P .once + onceFee) (4 * P (.amplified L hL) + ampFee) := by
  have ht : Public.tau (GHS5.Slot u c) (Salt p) ≤ 1000001/10^6 := by
    simp only [Public.tau,hs,GHS5.Slot,Fintype.card_prod,Fintype.card_fin,hu,hc,Nat.choose_two_right]
    norm_num
  have sum : ((Q+d:ℕ):ℝ) = 2^34 := by rw [hQ,hd]; norm_num
  have coeff : 2 * (2:ℝ)^34 = 2^35 := by norm_num
  unfold Transport.price onceFee ampFee
  rw [sum,coeff,hm,Nat.cast_pow,Nat.cast_ofNat]
  apply min_le_min
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
  · apply add_le_add le_rfl
    rw [hle,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)

def full (p : Profile) (base : Ietf.Primitives) (u c Q d L : ℕ) (hL : 1 ≤ L)
    (δ : ℝ) (P : Public.Mode → ℝ) : ℝ :=
  let ε := 1/(Fintype.card (Seed p):ℝ)
  (duplicateKeyMass p base u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
    1/(2:ℝ)^exceptionBits p) +
  2 * (failurePrice Q d δ ε (GHS5.tau u c (Salt p)) +
    jointPrice ε Q d (GHS5.tau u c (Salt p)) +
    (seedCost u c (Field p) (Salt p) (Seed p) Q + Transport.collision u c (Field p) (Salt p))) +
  Transport.price u c (Field p) (Salt p) (Q+d) L hL P

variable (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (base : Ietf.Primitives) (u c Q d L : ℕ) (hL : 1 ≤ L)
    (hu : u = 2^32) (hc : c = 2^64) (hQ : Q = 3*2^32) (hd : d = 2^32) (hle : L = 185364)
    (P : Public.Mode → ℝ) {x δ : ℝ}

include level variant hu hc hQ hd hle

private theorem combine (b y z : ℝ) (hb : Real.sqrt δ ≤ b)
    (lo : overhead b + onceFee ≤ y) (hi : overhead b + ampFee ≤ z)
    (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + y) (4 * P (.amplified L hL) + z) := by
  have nr : 8*p.seedSEBytes = 256 := by
    simp [Profile.seedSEBytes,Profile.secBytes,Profile.b,level,variant]
  have he : exceptionBits p = 9600 := by simp [exceptionBits,level,variant]
  have hm : Fintype.card (Field p) = 2^128 := by
    simp [Figure5Profile.Field,Figure5ExpansionAtom.byte_card,Profile.secBytes,Profile.b,level]
  have hs : Fintype.card (Salt p) = 2^256 := by
    simp [Salt,Figure5ExpansionAtom.byte_card,Profile.saltBytes,Profile.secBytes,Profile.b,level,variant]
  have hr : Fintype.card (Seed p) = 2^256 := by
    simp [Figure5Profile.Seed,Figure5ExpansionAtom.byte_card,nr]
  have ht : GHS5.tau u c (Salt p) ≤ 1000001/10^6 := by
    rw [GHS5.tau,hs,hu,hc,Nat.choose_two_right]
    norm_num
  have tn : 0 ≤ GHS5.tau u c (Salt p) := by unfold GHS5.tau; positivity
  have jf := joint _ tn ht
  have ff := failed _ _ _ hb ht
  have expense := add_le_add (screen p base u hu hm nr he)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ff jf)
      (add_le_add (read p u c Q hu hc hQ hm hs hr) (paired p u c hu hc hm hs))) (by norm_num : (0:ℝ) ≤ 2))
  have t := testing p u c Q d L hL P hu hc hQ hd hle hm hs
  have sum : x ≤ overhead b +
      min (2^35 * P .once + onceFee) (4 * P (.amplified L hL) + ampFee) := by
    apply h.trans
    unfold full
    dsimp only
    apply add_le_add _ t
    rw [hQ,hd,hr,Nat.cast_pow,Nat.cast_ofNat]
    rw [hQ] at expense
    exact expense
  rw [add_min] at sum
  apply sum.trans
  apply min_le_min <;> linarith only [lo,hi]

/-- Conditional on the separate worst-user estimate. -/
theorem statistical (rate : δ ≤ (2:ℝ)^(-(118.032:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(46.85:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(46.83:ℝ))) := by
  apply combine p level variant base u c Q d L hL hu hc hQ hd hle P _ _ _ (stat rate) _ _ h
  · exact le_trans (by norm_num [overhead,gap,onceFee]) stat_once
  · exact le_trans (by norm_num [overhead,gap,ampFee]) stat_many

/-- The elementary union bound with the single-user failure estimate. -/
theorem byUnion (rate : δ ≤ (2:ℝ)^32 * (2:ℝ)^(-(138.7:ℝ))) (h : x ≤ full p base u c Q d L hL δ P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(35.53:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(35.53:ℝ))) := by
  apply combine p level variant base u c Q d L hL hu hc hQ hd hle P _ _ _ (union rate) _ _ h
  · exact le_trans (by norm_num [overhead,gap,onceFee]) union_both
  · exact le_trans (by norm_num [overhead,gap,ampFee]) union_both

theorem byTable4 (h : x ≤ full p base u c Q d L hL (u * table4 p) P) :
    x ≤ min (2^35 * P .once + (2:ℝ)^(-(35.53:ℝ)))
      (4 * P (.amplified L hL) + (2:ℝ)^(-(35.53:ℝ))) := by
  refine byUnion p level variant base u c Q d L hL hu hc hQ hd hle P ?_ h
  have ten : FailureBounds.failureTenths (SamplerLaw.level p) = 1387 := by
    simp [SamplerLaw.level,level,FailureBounds.failureTenths]
  rw [hu,table4,ten,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  exact le_of_eq (by congr 2; norm_num)

omit level variant hu hc in
theorem amplification_size : 2*(Q+d) ≤ L^2 ∧ (L-1)^2 < 2*(Q+d) := by
  rw [hQ,hd,hle]
  decide

end
end Frodo.Security.SeedOnly.Wire.Bits640
