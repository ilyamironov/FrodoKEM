import SignedView
import SourceLaw
import SecurityProofs.Quantum.RewindLeftRight

/-! From the pointwise comparison to the normalized Figure 5 CCA advantage
    and one concrete multi-target FrodoPKE CPA adversary per mode. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n : ℕ} {W V : Type} [Fintype W] [Fintype V] [Nonempty V]
    [Fintype (Setup p u)]
    (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c : ℕ)
    (test : (GHS5.Slot u c → Rich p) →
      Signed.Test (GHS5.Slot u c) (Field p) (Salt p) V (Body p))

/-- Twice the absolute win bias in the left/right encryption game with
    shared expansion, a single hidden bit, and one reused key per user. -/
def pkeAdv (mode : Public.Mode) :=
  2 * Public.advantage (plainKeys p base u c) (plainEnc p base)
    (resample (Signed.adversary test mode))

/-- Equivalently, the same adversary makes exactly one sequential
    left/right call per slot under the appropriate user's public key.
    LeftRight.per_user proves the count for this schedule. -/
theorem pkeAdv_oracle (mode : Public.Mode) :
    pkeAdv base c test mode =
      2 * LeftRight.advantage
        ((flat (Fin u → Material p)).bind fun ks =>
          (tableLaw p).map fun T i => plainKey base T (ks i))
        (plainEnc p base) (resample (Signed.adversary test mode)) := by
  rw [pkeAdv,plainKeys,LeftRight.advantage_eq]

theorem finish (e : Setup p u → ℝ) (q L : ℕ) (hL : 1 ≤ L)
    (step : ∀ θ, law p u θ ≠ 0 →
      |actual base A c θ true - actual base A c θ false| ≤ e θ + min
        (2*q*Signed.delta (Public.ciphertexts (richEnc p base) (view base c θ))
            (test (view base c θ)) .once +
          32*(q:ℝ)^2*Public.tau (GHS5.Slot u c) (Salt p) / Fintype.card (Field p))
        (4*Signed.delta (Public.ciphertexts (richEnc p base) (view base c θ))
            (test (view base c θ)) (.amplified L hL) +
          64*((4*(L:ℝ)^2-1)/3)*q*Public.tau (GHS5.Slot u c) (Salt p) / Fintype.card (Field p))) :
    Parallel.ScoreCarry.measuredAdv base A c ≤ mean (law p u) e + min
      (2*q*pkeAdv base c test .once +
        32*(q:ℝ)^2*Public.tau (GHS5.Slot u c) (Salt p) / Fintype.card (Field p))
      (4*pkeAdv base c test (.amplified L hL) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau (GHS5.Slot u c) (Salt p) / Fintype.card (Field p)) := by
  rw [measuredAdv_eq_mean]
  have result := Signed.reduction (law p u) (view base c) (richEnc p base) test
    (actual base A c) e q L hL step
  rw [strip,strip] at result
  exact result

end
end Frodo.Security.SeedOnly.Wire
