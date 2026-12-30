import SignedGlobal
import ReleasePhase

/-! Apply the sharper phase estimate to the compiled one-pass test.
The score remains signed throughout the average over all four tapes. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Signed
open Frodo Figure5MixtureSecurity SHAKEMatrix
open private trial score_eq budget_le from Signed
open private averaged from SignedMean
open scoped Classical
noncomputable section

variable {I J M H : Type} [Fintype I] [Fintype J] [Fintype M] [Nonempty M]
    {msg : H → J → M} {q : ℕ}

private theorem once_sharp {k : ℕ} (c : Control.Compiled I J M H msg q k)
    (h₁ h₂ : H) (eq : msg h₁ = msg h₂) :
    2 * gap c h₁ h₂ ≤ (5/3)*q*signed c.plan (msg h₁) .once +
      (40/3)*(q:ℝ)^2*k / Fintype.card M := by
  rw [score_eq c h₁ h₂ eq]
  exact (trial c h₁ h₂ eq).signed_once_sharp q k c.length.le
    ((budget_le c.plan.probes c.cost).trans (Nat.mul_le_mul_right k c.length.le))

variable {S R W C : Type} [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
    [Fintype W] [Nonempty W]

/-- The monitor checks at most twice the largest salt multiplicity per
probe. Averaging this cost gives the one-pass guessing coefficient 80/3. -/
theorem delta_once_sharp
    (c : ∀ (s : J → S) (_ : W) (_ : J → C),
      Control.Compiled I J M H msg q (2 * occupancy (fun _ : J => ()) s))
    (left right : (J → M) → (J → R) → H) (ct : (J → M) → (J → R) → J → C)
    (l : ∀ m r, msg (left m r) = m) (rgt : ∀ m r, msg (right m r) = m) :
    2 * avgGap c left right ct ≤ (5/3)*q*delta ct (testOf c) .once +
      (80/3)*(q:ℝ)^2*Public.tau J S / Fintype.card M := by
  rw [delta, ← avgTest_eq]
  apply le_trans _ (le_of_eq (show (5/3)*q*avgTest c ct .once +
      ((80/3)*(q:ℝ)^2 / Fintype.card M)*Public.tau J S = _ by ring))
  apply averaged c left right ct .once _ _ (by positivity)
  intro m s r w
  have h := once_sharp (c s w (ct m r)) (left m r) (right m r)
    ((l m r).trans (rgt m r).symm)
  rw [l m r] at h
  apply h.trans_eq
  push_cast
  ring

end
end Frodo.Security.QuantumPuncture.Rewind.Signed
