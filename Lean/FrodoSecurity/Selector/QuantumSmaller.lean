import SecurityProofs.Quantum.Figure5.JointProgressCPA
import SecurityProofs.Quantum.MeasuredCCAComparison
import Selector.DuplicateQuantum
import Selector.QuantumArithmetic

/-! # Adaptive quantum security for the standard Frodo-640 and Frodo-976 profiles

The public query count, public depth, and measured decapsulation count
are independent caps. The single CPA test uses all the challenge slots.
The multiplier applies to the square root of its normalized advantage.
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
local notation "U" => (2^32:ℕ)

variable {p : Profile} {W : Type} [Fintype W] [LinearOrder (Derive p)] {n : ℕ}

private theorem source_smaller {k t d c m : ℕ} (budget : SmallerBudget k t d c m)
    (fl : 8*p.secBytes = k) (sa : 8*p.saltBytes = 2*k) (se : 8*p.seedSEBytes = 2*k)
    (err : 10*t ≤ FailureBounds.failureTenths (SamplerLaw.level p))
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n U)
    (ok : ∀ pk, Parallel.Fits (A.play pk) (3*d) (3*d) d)
    (pos : 0 < 2*(3*d)+2*d) :
    |source base A c true - source base A c false| ≤
      2^m * Real.sqrt (clockPkeAdv base A (3*d) (3*d) d ok pos
        (finProdFinEquiv (m:=U) (n:=c)).symm) + 1/2^26 := by
  have prob : table4 p ≤ 1 / (2:ℝ)^t := by
    rw [table4, one_div, ← Real.rpow_natCast (2:ℝ) t,
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : 10*(t:ℝ) ≤ (FailureBounds.failureTenths (SamplerLaw.level p):ℝ) := by
      exact_mod_cast err
    linarith only [h]
  have dup := duplicateKeyMass_32_le p base U rfl
  rw [se] at dup
  apply (source_cca_bound_by_pke base A c (3*d) (3*d) d ok pos
    (finProdFinEquiv (m:=U) (n:=c)).symm).trans
  simp only [MeasuredComparison.jointBranchLoss, QuantumExtract.sharpScale, seedMass,
    Figure5ProspectiveCollision.tapeBudget, issueCost, clockGuess, Figure5QuantumCPA.Pair,
    Figure5Profile.Seed, Figure5Profile.Field, Figure5Profile.Salt,
    Fintype.card_prod, byte_card, fl, sa, se]
  exact smallerNumbers budget (abs_nonneg _) dup ((tableFailureMass_lt p).le.trans prob)
    ((MeasuredComparison.exception_le_table4 p).trans prob)

/-- Frodo-640 with 2^32 users and 32 challenges per user, at most 3·2^32
public queries and layers, and at most 2^32 measured decapsulations. -/
theorem source_cca_bound_640_tight (lev : p.level = .l640) (std : p.variant = .standard)
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n U)
    (ok : ∀ pk, Parallel.Fits (A.play pk) (3*2^32) (3*2^32) (2^32)) :
    |source base A (2^5) true - source base A (2^5) false| ≤
      2^37 * Real.sqrt (clockPkeAdv base A (3*2^32) (3*2^32) (2^32) ok (by decide)
        (finProdFinEquiv (m:=U) (n:=2^5)).symm) + 1/2^26 := by
  refine source_smaller (k:=128) (t:=138) (c:=2^5) (m:=37) (d:=2^32)
    (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_ ?_ ?_ ?_ base A ok (by decide)
  all_goals simp [KEM.Profile.saltBytes, KEM.Profile.seedSEBytes, std, KEM.Profile.secBytes,
    KEM.Profile.b, lev, SamplerLaw.level, FailureBounds.failureTenths]

/-- Frodo-976 with 2^32 users and 2^32 challenges per user, at most 3·2^64
public queries and layers, and at most 2^64 measured decapsulations. -/
theorem source_cca_bound_976_tight (lev : p.level = .l976) (std : p.variant = .standard)
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n U)
    (ok : ∀ pk, Parallel.Fits (A.play pk) (3*2^64) (3*2^64) (2^64)) :
    |source base A (2^32) true - source base A (2^32) false| ≤
      2^69 * Real.sqrt (clockPkeAdv base A (3*2^64) (3*2^64) (2^64) ok (by decide)
        (finProdFinEquiv (m:=U) (n:=2^32)).symm) + 1/2^26 := by
  refine source_smaller (k:=192) (t:=199) (c:=2^32) (m:=69) (d:=2^64)
    (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_ ?_ ?_ ?_ base A ok (by decide)
  all_goals simp [KEM.Profile.saltBytes, KEM.Profile.seedSEBytes, std, KEM.Profile.secBytes,
    KEM.Profile.b, lev, SamplerLaw.level, FailureBounds.failureTenths]

end
end Frodo.Security.Figure5MeasuredMulti.Parallel.ScoreCarry
