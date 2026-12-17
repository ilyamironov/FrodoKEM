import OwnerTrial

/-! Average the user distribution over all simulated tapes. The unused
probability mass is exactly the probability that the selector abstains. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W]
    [NeZero u] [LinearOrder (Derive p)]
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c Q : ℕ) (b : Bool)
    (T : Figure5Expansion.Table p) (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)

def selWeight (i : Fin u) : ℝ :=
  avgTrial p u c fun k f v m s => trialWeight base A c Q b T pk g fb k f v m s i

theorem selWeight_nonneg (i : Fin u) :
    0 ≤ selWeight base A c Q b T pk g fb i :=
  avgTrial_nonneg p u c _ fun k f v m s =>
    trialWeight_nonneg base A c Q b T pk g fb k f v m s i

theorem selWeight_sum (D d : ℕ) (fit : ∀ keys, Parallel.Fits (A.play keys) D Q d) :
    ∑ i, selWeight base A c Q b T pk g fb i ≤ 1 := by
  unfold selWeight
  rw [← avgTrial_sum p u c (trialWeight base A c Q b T pk g fb)]
  refine le_trans ?_ (avgTrial_const p u c 1).le
  exact avgTrial_mono p u c _ _ (trialWeight_sum base A c Q b T pk g fb D d fit)

theorem selWeight_enc_eq (T T' : Figure5Expansion.Table p)
    (pk : Fin u → Pub p) (g : G₁ p) (fb : Fin u → Field p)
    (i : Fin u) (henc : T .enc = T' .enc) :
    selWeight base A c Q b T pk g fb i = selWeight base A c Q b T' pk g fb i := by
  apply congrArg (avgTrial p u c)
  funext k f v m s
  exact trialWeight_enc_eq base A c Q b T pk g fb T' k f v m s i henc

end
end Frodo.Security.SeedOnly.Wire
