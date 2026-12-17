import EqualLimits
import PublicCCA

/-!
# Quantum comparison at the common limits

These inequalities take the failure probabilities printed in the first
table as inputs. The same arithmetic works for all u ≤ 2^32 and c ≤ 2^64.
All exponents are exact. The fractional powers are checked by integer
power comparisons on rational upper and lower bounds.
-/
namespace Frodo.Security.SeedOnly.Wire.EqualLimits
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5Expansion Rewind
open Frodo.KEM (Profile)
open private Bits640.split Bits640.pow_eq from SignedBits
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option exponentiation.threshold 2048

private def τmax : ℝ := 1000001 / 10^6

/-- Upper bounds for the two additive losses with a common non-CPA term. -/
private def common (e : ℕ) (b : ℝ) : ℝ :=
  1/2^126 + 2 * ((3*2^64 * (2 * (1414214/10^6) * b) +
    2^64 * (2*(1/2^192) + 2*(1/2^191)))^2 + 2^104 / 2^e +
    (1/2^139 + 1/2^384))

private def once (e : ℕ) (b : ℝ) : ℝ :=
  common e b + 32*(2^66)^2*τmax/2^e

private def amp (e : ℕ) (b : ℝ) : ℝ :=
  common e b + 64*((4*12148002000^2-1)/3)*2^66*τmax/2^e

private theorem pair_bound (n a : ℕ) (h : n ≤ 2^a) :
    (n.choose 2 : ℝ) ≤ 2^(2*a) := by
  have hn : n.choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
  rw [Nat.mul_comm 2 a,pow_mul]
  exact_mod_cast hn.trans (Nat.pow_le_pow_left h _)

private theorem salt_bound (n : ℕ) (hn : n ≤ 2^96) (e : ℕ) (lo : 192 ≤ e) :
    1 + (n.choose 2 : ℝ) / 2^(2*e) ≤ τmax := by
  have large : (2:ℝ)^384 ≤ 2^(2*e) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := pair_bound n 96 hn
  apply le_trans (b := (1:ℝ) + 2^(2*96)/2^384)
  · gcongr
  · norm_num [τmax]

private theorem failure (e : ℕ) (lo : 192 ≤ e) (δ b T : ℝ)
    (hb : Real.sqrt δ ≤ b) (ht : T ≤ τmax) :
    GHS5.failurePrice (3*2^64) (2^64) δ (1/(2:ℝ)^(2*e)) T ≤
      (3*2^64 * (2 * (1414214/10^6) * b) +
        2^64 * (2*(1/2^192) + 2*(1/2^191)))^2 := by
  have small : (1:ℝ)/2^(2*e) ≤ 1/2^384 := one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have rt : Real.sqrt (T*(1/2^(2*e))) ≤ 1/2^191 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact (mul_le_mul ht small (by positivity) (by norm_num [τmax])).trans (by norm_num [τmax])
  have re : Real.sqrt ((1:ℝ)/2^(2*e)) ≤ 1/2^192 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, small.trans (by norm_num)⟩
  have r2 : Real.sqrt 2 ≤ 1414214/10^6 := by rw [Real.sqrt_le_iff]; norm_num
  unfold GHS5.failurePrice
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  gcongr <;> norm_num

private theorem joint (e : ℕ) (T : ℝ) (nt : 0 ≤ T) (ht : T ≤ τmax) :
    GHS5.jointPrice (1/(2:ℝ)^(2*e)) (3*2^64) (2^64) T ≤ 2^104 / 2^e := by
  have re : Real.sqrt ((1:ℝ)/2^(2*e)) = 1/2^e := by
    rw [Nat.mul_comm 2 e,pow_mul,← one_div_pow,Real.sqrt_sq (by positivity)]
  have r2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  rw [GHS5.jointPrice_eq,re,mul_one_div]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (b := (8:ℝ)*(3*2^64*2^32 + 2^64*(τmax+2*2)))
  · gcongr <;> norm_num [Real.sqrt_le_iff]
  · norm_num [τmax]

private theorem seeds (n : ℕ) (hn : n ≤ 2^96) (e : ℕ) (lo : 192 ≤ e) :
    Real.sqrt (n * (5 / (2:ℝ)^(2*e) +
      4 * ((3*2^64:ℝ)+n)/(2^e * (2:ℝ)^(2*e)))) ≤ 1/2^139 := by
  have hn' : (n:ℝ) ≤ 2^96 := by exact_mod_cast hn
  have he : 384 ≤ 2*e := by omega
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply le_trans (b := (2:ℝ)^96 * (5/2^384 + 4*(3*2^64+2^96)/(2^192*2^384)))
  · gcongr <;> norm_num
  · norm_num

private theorem pairs (n : ℕ) (hn : n ≤ 2^96) (e : ℕ) (lo : 192 ≤ e) :
    (n.choose 2 : ℝ) / (2^e * (2:ℝ)^(2*e)) ≤ 1/2^384 := by
  have h := pair_bound n 96 hn
  have he : 384 ≤ 2*e := by omega
  apply le_trans (b := (2:ℝ)^(2*96) / (2^192 * 2^384))
  · gcongr <;> norm_num
  · norm_num

private theorem sqrt_rate (E x b : ℝ) (n k m : ℕ)
    (sum : E = (↑(2*n):ℝ) + x) (nz : k ≠ 0) (frac : x * k = (m:ℝ))
    (hb : 0 ≤ b) (bound : 1/2^m ≤ (b^2)^k) :
    Real.sqrt ((2:ℝ)^(-E)) ≤ b / 2^n := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sum,Bits640.split,Nat.mul_comm 2 n,pow_mul,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_pow_le_pow_left₀ nz (by positivity)
  rw [Bits640.pow_eq k m x frac]
  exact bound

private theorem rounded (y E : ℝ) (n k m : ℕ) (x r : ℝ)
    (sum : E = (n:ℝ) + x) (nz : k ≠ 0) (frac : x * k = (m:ℝ))
    (bound : r^k ≤ 1/2^m) (hy : y ≤ r / 2^n) :
    y ≤ (2:ℝ)^(-E) := by
  rw [sum,Bits640.split]
  refine hy.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply le_of_pow_le_pow_left₀ nz (by positivity)
  rw [Bits640.pow_eq k m x frac]
  exact bound

private theorem screen (p : Profile) (base : Ietf.Primitives) (u e : ℕ)
    (hu : u ≤ 2^32) (lo : 192 ≤ e)
    (hm : (Fintype.card (Field p) : ℝ) = 2^e) (hr : 8*p.seedSEBytes = 2*e) :
    duplicateKeyMass p base u + (u.choose 2 : ℝ)/Fintype.card (Field p) +
      1/(2:ℝ)^exceptionBits p ≤ 1/2^126 := by
  have dup := duplicateKeyMass_le p base u
  rw [seedMass,hr] at dup
  have hu' := pair_bound u 32 hu
  have he : 384 ≤ 2*e := by omega
  have hex : 384 ≤ exceptionBits p := (show 384 ≤ 9600 by decide).trans (exceptionBits_min p)
  have hg : 384 ≤ Spreadness.gamma (SamplerLaw.level p) := by
    rw [← gamma_split]
    omega
  rw [hm]
  refine (add_le_add (add_le_add dup le_rfl) le_rfl).trans ?_
  apply le_trans (b := (2:ℝ)^(2*32) * (1/2^384 + 1/2^384) + 2^(2*32)/2^192 + 1/2^384)
  · gcongr <;> norm_num
  · norm_num

variable (p : Profile) (std : p.variant = .standard) (base : Ietf.Primitives)
  (u c : ℕ) (hu : u ≤ 2^32) (hc : c ≤ 2^64) (δ : ℝ) (P : Public.Mode → ℝ)

local notation "total" => Bits640.full p base u c (3*2^64) (2^64) 12148002000 (by decide) δ P

/-- The page 7 convention gives an upper bound on the right hand side of
the reduction. The CPA advantages remain symbolic with separate multipliers. -/
def row (P : Public.Mode → ℝ) (x y : ℝ) :=
  min (2^67 * P .once + (2:ℝ)^(-x))
      (4 * P (.amplified 12148002000 (by decide)) + (2:ℝ)^(-y))

include std hu hc

private theorem envelope (e : ℕ) (hsec : 8*p.secBytes = e) (lo : 192 ≤ e)
    (b : ℝ) (hb : Real.sqrt δ ≤ b) (x y : ℝ)
    (once_le : once e b ≤ 2^(-x)) (amp_le : amp e b ≤ 2^(-y)) :
    total ≤ row P x y := by
  have hr : 8*p.seedSEBytes = 2*e := by rw [Profile.seedSEBytes,std]; dsimp; omega
  have hs : 8*p.saltBytes = 2*e := by rw [Profile.saltBytes,std]; dsimp; omega
  have M : (Fintype.card (Field p) : ℝ) = 2^e := by
    simp [Figure5Profile.Field,Figure5ExpansionAtom.byte_card,hsec]
  have S : (Fintype.card (Salt p) : ℝ) = 2^(2*e) := by
    simp [Salt,Figure5ExpansionAtom.byte_card,hs]
  have R : (Fintype.card (Seed p) : ℝ) = 2^(2*e) := by
    simp [Figure5Profile.Seed,Figure5ExpansionAtom.byte_card,hr]
  have hn : u*c ≤ 2^96 := (Nat.mul_le_mul hu hc).trans (by decide)
  have ht : GHS5.tau u c (Salt p) ≤ τmax := by
    rw [GHS5.tau,S]
    exact salt_bound (u*c) hn e lo
  have ht' : Public.tau (GHS5.Slot u c) (Salt p) ≤ τmax := by
    simpa only [GHS5.tau,Public.tau,GHS5.Slot,Fintype.card_prod,Fintype.card_fin] using ht
  have tiny : seedCost u c (Field p) (Salt p) (Seed p) (3*2^64) ≤ 1/2^139 := by
    simp only [seedCost,GHS5.Slot,Fintype.card_prod,Fintype.card_fin,M,R,S,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    simpa only [Nat.cast_mul] using seeds (u*c) hn e lo
  have pair : Transport.collision u c (Field p) (Salt p) ≤ 1/2^384 := by
    simp only [Transport.collision,GHS5.Slot,Fintype.card_prod,Fintype.card_fin,M,S]
    exact pairs (u*c) hn e lo
  have fail := failure e lo δ b _ hb ht
  have jj := joint e _ (by unfold GHS5.tau; positivity) ht
  rw [← R] at fail
  have jj' : GHS5.jointPrice (1/(Fintype.card (Seed p):ℝ)) (3*2^64) (2^64)
      (GHS5.tau u c (Salt p)) ≤ 2^104 / 2^e := by rw [R]; exact jj
  have exp := add_le_add (screen p base u e hu lo M hr)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add fail jj') (add_le_add tiny pair))
      (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans (b := common e b + min
    (2^67 * P .once + 32*(2^66)^2*τmax/2^e)
    (4 * P (.amplified 12148002000 (by decide)) +
      64*((4*12148002000^2-1)/3)*2^66*τmax/2^e))
  · unfold Bits640.full
    dsimp only
    apply add_le_add exp
    rw [price_at_limits]
    rw [M]
    apply min_le_min
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (by positivity)) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht' (by norm_num)) (by positivity))
  · rw [add_min]
    unfold row
    apply min_le_min
    · rw [add_left_comm]; exact add_le_add le_rfl once_le
    · rw [add_left_comm]; exact add_le_add le_rfl amp_le

theorem dlwe976 (lev : p.level = .l976)
    (rate : δ ≤ (2:ℝ)^(-(198.27:ℝ))) :
    total ≤ row P 54.99 52.58 := by
  refine envelope p std base u c hu hc δ P 192 (by simp [Profile.secBytes,Profile.b,lev])
    (by decide) (91067/10^5/2^99) ?_ _ _ ?_ ?_
  · refine (Real.sqrt_le_sqrt rate).trans ?_
    apply sqrt_rate _ 0.27 _ 99 100 27 <;> norm_num
  · apply rounded _ _ 54 100 99 0.99 (50347/10^5) <;>
      norm_num [once,common,τmax]
  · apply rounded _ _ 52 50 29 0.58 (66896/10^5) <;>
      norm_num [amp,common,τmax]

theorem single976 (lev : p.level = .l976)
    (rate : δ ≤ (2:ℝ)^(-(199.6:ℝ))) :
    total ≤ row P 54.99 52.58 :=
  dlwe976 p std base u c hu hc δ P lev
    (rate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))

theorem statistical976 (lev : p.level = .l976)
    (rate : δ ≤ (2:ℝ)^(-(175.928:ℝ))) :
    total ≤ row P 40.75 40.75 := by
  refine envelope p std base u c hu hc δ P 192 (by simp [Profile.secBytes,Profile.b,lev])
    (by decide) (51264/10^5/2^87) ?_ _ _ ?_ ?_
  · refine (Real.sqrt_le_sqrt rate).trans ?_
    apply sqrt_rate _ 1.928 _ 87 125 241 <;> norm_num
  · apply rounded _ _ 40 4 3 0.75 (59460/10^5) <;>
      norm_num [once,common,τmax]
  · apply rounded _ _ 40 4 3 0.75 (59460/10^5) <;>
      norm_num [amp,common,τmax]

theorem single1344 (lev : p.level = .l1344)
    (rate : δ ≤ (2:ℝ)^(-(252.5:ℝ))) :
    total ≤ row P 116.93 115.90 := by
  refine envelope p std base u c hu hc δ P 256 (by simp [Profile.secBytes,Profile.b,lev])
    (by decide) (84090/10^5/2^126) ?_ _ _ ?_ ?_
  · refine (Real.sqrt_le_sqrt rate).trans ?_
    apply sqrt_rate _ 0.5 _ 126 2 1 <;> norm_num
  · apply rounded _ _ 116 100 93 0.93 (52485/10^5) <;>
      norm_num [once,common,τmax]
  · apply rounded _ _ 115 10 9 0.9 (53588/10^5) <;>
      norm_num [amp,common,τmax]

theorem statistical1344 (lev : p.level = .l1344)
    (rate : δ ≤ (2:ℝ)^(-(227.399:ℝ))) :
    total ≤ row P 92.22 92.22 := by
  refine envelope p std base u c hu hc δ P 256 (by simp [Profile.secBytes,Profile.b,lev])
    (by decide) (61579/10^5/2^113) ?_ _ _ ?_ ?_
  · refine (Real.sqrt_le_sqrt rate).trans ?_
    apply sqrt_rate _ 1.399 _ 113 1000 1399 <;> norm_num
  · apply rounded _ _ 92 50 11 0.22 (85856/10^5) <;>
      norm_num [once,common,τmax]
  · apply rounded _ _ 92 50 11 0.22 (85856/10^5) <;>
      norm_num [amp,common,τmax]

theorem dlwe1344 (lev : p.level = .l1344)
    (rate : δ ≤ (2:ℝ)^(-(250.14:ℝ))) :
    total ≤ row P 114.88 114.56 := by
  refine envelope p std base u c hu hc δ P 256 (by simp [Profile.secBytes,Profile.b,lev])
    (by decide) (95264/10^5/2^125) ?_ _ _ ?_ ?_
  · refine (Real.sqrt_le_sqrt rate).trans ?_
    apply sqrt_rate _ 0.14 _ 125 50 7 <;> norm_num
  · apply rounded _ _ 114 25 22 0.88 (54336/10^5) <;>
      norm_num [once,common,τmax]
  · apply rounded _ _ 114 25 14 0.56 (67830/10^5) <;>
      norm_num [amp,common,τmax]

end
end Frodo.Security.SeedOnly.Wire.EqualLimits

namespace Frodo.Security.SeedOnly.Wire.EqualLimits
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Figure5MeasuredMulti
open Figure5Expansion Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8500
set_option synthInstance.maxSize 5200
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

theorem seed_large (p : Profile) (std : p.variant = .standard) : 4 ≤ Fintype.card (Seed p) := by
  cases lev : p.level <;>
    simp [Figure5Profile.Seed, Figure5ExpansionAtom.byte_card, Profile.seedSEBytes,
      Profile.secBytes, Profile.b, lev, std]

theorem table4_976 {p : Profile} (lev : p.level = .l976) :
    table4 p ≤ (2:ℝ)^(-(199.6:ℝ)) := by
  have ten : FailureBounds.failureTenths (SamplerLaw.level p) = 1996 := by
    simp [SamplerLaw.level,lev,FailureBounds.failureTenths]
  rw [table4,ten]
  exact le_of_eq (by congr 1; norm_num)

theorem table4_1344 {p : Profile} (lev : p.level = .l1344) :
    table4 p ≤ (2:ℝ)^(-(252.5:ℝ)) := by
  have ten : FailureBounds.failureTenths (SamplerLaw.level p) = 2525 := by
    simp [SamplerLaw.level,lev,FailureBounds.failureTenths]
  rw [table4,ten]
  exact le_of_eq (by congr 1; norm_num)

variable {p : Profile} {n : ℕ} {W : Type} [Fintype W] [LinearOrder (Derive p)] [Fintype (Setup p 1)]
  (std : p.variant = .standard) (base : Ietf.Primitives)
  (A : Table p → Parallel.Strategy p W n 1) (c D : ℕ) [NeZero c] (hc : c ≤ 2^64)
  (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D (3*2^64) (2^64))

local notation "tests" => pkeAdv base c (publicTest base A c D (3*2^64) (2^64) fit)

private theorem singleton (large : 4 ≤ Fintype.card (Seed p)) :
    publicAdv base A c ≤ Bits640.full p base 1 c (3*2^64) (2^64) 12148002000
      (by decide) (table4 p) tests := by
  refine publicCCA_of_le base A c D (3*2^64) (2^64) fit large 12148002000
    (by decide) amplification_minimum.1 _ ?_
  exact (publicSelFail_le_worst base _).trans (by simpa using publicWorst_le_union p 1)

include std hc

/-- One FrodoKEM-976 user. The two rows c = 1 and c = 2^64 follow directly
from the checked single-user error, even with unlimited expansion access. -/
theorem publicSingle976 (lev : p.level = .l976) :
    publicAdv base A c ≤ row tests 54.99 52.58 := by
  exact (singleton base A c D fit (seed_large p std)).trans
    (single976 p std base 1 c (by decide) hc _ _ lev (table4_976 lev))

/-- One FrodoKEM-1344 user, with any positive c up to the common limit. -/
theorem publicSingle1344 (lev : p.level = .l1344) :
    publicAdv base A c ≤ row tests 116.93 115.90 := by
  exact (singleton base A c D fit (seed_large p std)).trans
    (single1344 p std base 1 c (by decide) hc _ _ lev (table4_1344 lev))

end
end Frodo.Security.SeedOnly.Wire.EqualLimits
