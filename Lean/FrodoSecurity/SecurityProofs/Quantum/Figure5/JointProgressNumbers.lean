import SecurityProofs.Quantum.Figure5.JointProgressCPA
import SecurityProofs.Quantum.MeasuredCCAComparison

/-!
## Standard Frodo-1344, at most 2^96 issued slots

The illustrative budget permits 3·2^64 public queries in total, as many
public layers, and 2^64 measured decapsulations.  The calculation keeps
the CPA advantage and duplicate-public-key probability symbolic.
It prices no gates and assumes no numerical hardness conjecture.
-/

namespace Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture QuantumDecapInstrument
open Figure5Expansion Figure5ExpansionAtom
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
attribute [local instance 2100] scoreDeriveEq
attribute [local instance 2000] monitorDBFinite
set_option synthInstance.maxSize 3400
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024
private theorem round1344 : (2:ℝ)^(-(2525:ℝ)/10) ≤ (71:ℝ)/100/2^252 := by
  have h : ((2:ℝ)^(-(2525:ℝ)/10))^2 = 1/2^505 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(2525:ℝ)/10*(↑(2:ℕ):ℝ) = -((505:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,one_div]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h]
  norm_num

private theorem joint1344 (g d u : ℕ) (a b : ℝ)
    (hg : g=2*(3*2^64)+(3*2^64)+2^32*2^64) (hd : d=2^64) (hu : u=2^32)
    (ha : a ≤ (2:ℝ)^(-(2525:ℝ)/10)) (hb : b ≤ (2:ℝ)^(-(2525:ℝ)/10)) :
    2*((d:ℝ)*((g+d:ℕ):ℝ)*(4*Real.sqrt 2*Real.sqrt (1/2^512)) +
      (d:ℝ)*(4*Real.sqrt (1/2^512)) +
      8*((g:ℝ)+d)^2*(u:ℝ)*a + b) ≤ 3/4/2^24 := by
  have hs : Real.sqrt ((1:ℝ)/2^512) ≤ 1/2^256 := Real.sqrt_le_iff.mpr (by norm_num)
  have ht : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have h := mul_le_mul_of_nonneg_left (ha.trans round1344) (by positivity : 0 ≤ 8*((g:ℝ)+d)^2*(u:ℝ))
  have m := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) hs
    (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 4*2)) (by positivity : 0 ≤ (d:ℝ)*((g+d:ℕ):ℝ))
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
    (Nat.cast_nonneg (α:=ℝ) d)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add m k) h) (hb.trans round1344))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [hg,hd,hu]
  norm_num

private theorem clock1344 (P : ℝ) (hp : 0 ≤ P) :
    4*Real.sqrt (((3*(2:ℝ)^64)+2^64)*(2*(3*2^64)+2*2^64)*
      (P+(1+(((2^32*2^64:ℕ).choose 2):ℝ)/(2:ℝ)^512)/2^256)) ≤
      2^69*Real.sqrt P + 1/2^56 := by
  have h : Real.sqrt (((3*(2:ℝ)^64)+2^64)*(2*(3*2^64)+2*2^64)*
      (P+(1+(((2^32*2^64:ℕ).choose 2):ℝ)/(2:ℝ)^512)/2^256)) ≤
      2^67*Real.sqrt P + 1/2^58 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq,mul_pow,Real.sq_sqrt hp]
    norm_num [Nat.choose_two_right]
    linarith only [Real.sqrt_nonneg P,hp]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  ring

private theorem issue1344 :
    2*(2:ℝ)^96*(2*Real.sqrt (4/(2^512*2^256)+8*(2*(3*2^64)+2^64+2^32*2^64)/(2^256*2^512))) ≤
      1/2^56 := by
  have h : Real.sqrt (4/((2:ℝ)^512*2^256)+8*(2*(3*2^64)+2^64+2^32*2^64)/(2^256*2^512)) ≤
      1/2^154 := Real.sqrt_le_iff.mpr (by norm_num)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ 2*(2:ℝ)^96)).trans
  norm_num
local notation "U" => (2^32:ℕ)
local notation "C" => (2^64:ℕ)
local notation "Q" => (3*C:ℕ)

private theorem numbers1344 (P κ a b : ℝ) (hp : 0 ≤ P)
    (ha : a ≤ (2:ℝ)^(-(2525:ℝ)/10)) (hb : b ≤ (2:ℝ)^(-(2525:ℝ)/10)) :
    4*Real.sqrt (((Q:ℝ)+C)*((2*Q+2*C:ℕ):ℝ)*
      (P+(1+((U*C).choose 2:ℝ)/((2^512:ℕ):ℝ))/((2^256:ℕ):ℝ))) +
    κ + ((U).choose 2:ℝ) / ((2^256:ℕ):ℝ) +
    2*((C:ℝ)*((2*Q+Q+U*C+C:ℕ):ℝ)*(4*Real.sqrt 2*Real.sqrt (1/2^512)) +
      (C:ℝ)*(4*Real.sqrt (1/2^512)) +
      8*(((2*Q+Q+U*C:ℕ):ℝ)+C)^2*(U:ℝ)*a + b) +
    2*((U*C:ℕ):ℝ)*(2*Real.sqrt (4/((2^512*2^256:ℕ):ℝ)+8*((2*Q+C+U*C:ℕ):ℝ)/((2^256*2^512:ℕ):ℝ))) +
    ((U*C).choose 2:ℝ)/(((2^256:ℕ):ℝ)*((2^512:ℕ):ℝ)) ≤ 2^69*Real.sqrt P + κ + 4/5/2^24 := by
  have hi :
      2*((U*C:ℕ):ℝ)*(2*Real.sqrt (4/((2^512*2^256:ℕ):ℝ)+8*((2*Q+C+U*C:ℕ):ℝ)/((2^256*2^512:ℕ):ℝ))) ≤
      1/2^56 := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
      show (2:ℝ)^32*2^64=2^96 by norm_num] using issue1344
  have hc :
      4*Real.sqrt (((Q:ℝ)+C)*((2*Q+2*C:ℕ):ℝ)*
      (P+(1+((U*C).choose 2:ℝ)/((2^512:ℕ):ℝ))/((2^256:ℕ):ℝ))) ≤
      2^69*Real.sqrt P + 1/2^56 := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using clock1344 P hp
  have hj := joint1344 _ _ _ a b rfl rfl rfl ha hb
  apply (add_le_add_left (add_le_add (add_le_add (add_le_add_left (add_le_add_left hc κ) _) hj) hi) _).trans
  norm_num [Nat.choose_two_right]
  linarith only

/-- 2^32 users with 2^64 challenge slots per user. This is a reduction
to one concrete multi-target CPA test, not an absolute bit-security claim.
The term 2^69 multiplies the square root of the *normalized* CPA gap. -/
theorem source_cca_bound_1344 {p : Profile} (lev : p.level = .l1344) (std : p.variant = .standard)
    {W : Type} [Fintype W] [LinearOrder (Derive p)] {n : ℕ}
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n U)
    (ok : ∀ pk, Parallel.Fits (A.play pk) Q Q C) :
    |source base A C true - source base A C false| ≤
      2^69 * Real.sqrt (clockPkeAdv base A Q Q C ok (by decide) (finProdFinEquiv (m:=U) (n:=C)).symm) +
      duplicateKeyMass p base U + 4/5/2^24 := by
  have fl : 8*p.secBytes = 256 := by simp [KEM.Profile.secBytes,KEM.Profile.b,lev]
  have sa : 8*p.saltBytes = 512 := by
    simp [KEM.Profile.saltBytes,std,KEM.Profile.secBytes,KEM.Profile.b,lev]
  have se : 8*p.seedSEBytes = 512 := by
    simp [KEM.Profile.seedSEBytes,std,KEM.Profile.secBytes,KEM.Profile.b,lev]
  have prob : table4 p = (2:ℝ)^(-(2525:ℝ)/10) := by
    have ten : FailureBounds.failureTenths (SamplerLaw.level p)=2525 := by
      simp [SamplerLaw.level,lev,FailureBounds.failureTenths]
    rw [table4,ten,Nat.cast_ofNat]
  have mass : (tableFailureMass p).toReal ≤ (2:ℝ)^(-(2525:ℝ)/10) :=
    (tableFailureMass_lt p).le.trans_eq prob
  have bad : exceptionalBound p ≤ (2:ℝ)^(-(2525:ℝ)/10) :=
    (MeasuredComparison.exception_le_table4 p).trans_eq prob
  apply (source_cca_bound_by_pke base A C Q Q C ok (by decide) (finProdFinEquiv (m:=U) (n:=C)).symm).trans
  simp only [MeasuredComparison.jointBranchLoss, QuantumExtract.sharpScale, seedMass,
    Figure5ProspectiveCollision.tapeBudget, issueCost, clockGuess, Figure5QuantumCPA.Pair, Figure5Profile.Seed, Figure5Profile.Field, Figure5Profile.Salt,
    Fintype.card_prod, byte_card, fl, sa, se]
  exact numbers1344 _ _ _ _ (abs_nonneg _) mass bad

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
