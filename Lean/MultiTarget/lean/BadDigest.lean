import SourceSetup
import Figure5Transfer
import Selector.DuplicateQuantum

/-! The screened event in the reduction is exactly the existing
    registered-digest collision event. Its pair count uses users only. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 78000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

variable (p : Profile) (base : Ietf.Primitives) (u c : ℕ) [Fintype (Setup p u)]

theorem badDigest_eq :
    (mean (law p u) fun θ => if Function.Injective (digest (cfg base c θ)) then (0:ℝ) else 1) =
      digestBadMass p base u c := by
  rw [mean_law,digestBadMass,setupMean]
  apply congrArg (mean _)
  funext coins
  apply congrArg (mean _)
  funext T
  apply congrArg (mean _)
  funext g
  rw [const_mean]
  change _ = Figure5ProspectiveCollision.bad (digest (cfg base c (coins,T,g)))
  unfold Figure5ProspectiveCollision.bad
  by_cases ok : Function.Injective (digest (cfg base c (coins,T,g))) <;> simp only [ok, ↓reduceIte]

theorem badDigest_le :
    (mean (law p u) fun θ => if Function.Injective (digest (cfg base c θ)) then (0:ℝ) else 1) ≤
      duplicateKeyMass p base u + (u.choose 2 : ℝ) / Fintype.card (Field p) :=
  (badDigest_eq p base u c).trans_le (digestBadMass_le p base u c)

theorem badDigest_bound :
    (mean (law p u) fun θ => if Function.Injective (digest (cfg base c θ)) then (0:ℝ) else 1) ≤
      (u.choose 2 : ℝ) * (seedMass p + 1 / 2^Spreadness.gamma (SamplerLaw.level p)) +
        (u.choose 2 : ℝ) / Fintype.card (Field p) :=
  (badDigest_le p base u c).trans (add_le_add (duplicateKeyMass_le p base u) le_rfl)

theorem badDigest_32 (hu : u = 2^32) :
    (mean (law p u) fun θ => if Function.Injective (digest (cfg base c θ)) then (0:ℝ) else 1) <
      2^63 / 2^(8*p.seedSEBytes) + (u.choose 2 : ℝ) / Fintype.card (Field p) :=
  (badDigest_le p base u c).trans_lt (add_lt_add_left (duplicateKeyMass_32_lt p base u hu) _)

end
end Frodo.Security.SeedOnly.Wire
