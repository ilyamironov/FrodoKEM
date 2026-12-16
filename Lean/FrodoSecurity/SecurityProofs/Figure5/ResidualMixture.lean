import SecurityProofs.Figure5.ResidualCPA
import SecurityProofs.Figure5.MixtureSecurity

/-! One signed CPA comparison for a shared random setup. The challenge
bit has a fixed orientation across all setups and private tapes. -/
namespace Frodo.Security.Figure5ResidualCPA
open Games OracleComp STChallenge Figure5Matching
open UCCAAverage (mean_expect bind_mass uniform_mass expect)
open Figure5MixtureSecurity (mean mean_add mean_scale const_mean mean_win)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 450000

variable {T PK SK C M R S : Type} {u : ℕ}
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]

section
variable {X : Type} [Fintype X] [Nonempty X]

open private point_sample point_exact from SecurityProofs.Figure5.ResidualCPA in
private theorem random_signed [Fintype PK] [Fintype SK]
    (P : ExplicitPKE PK SK C M R) (hk : probFailure P.keygen = 0)
    (cap : ℕ) (row : X → (Fin u → PK) → Row u M S) (coins : X → Bits → R) (dummy : M)
    (a : X → (Fin u → PK) → Flow u C S R)
    (bounded : ∀ x pub, Quota (a x pub) (fun _ => cap)) :
    DeferredSampling.mean (fun x => risk P (row x) (coins x) dummy (a x) true) =
      NoiseSigned.signed (runROM (Games.indCPA (base P) u cap (randomTester P row coins dummy a))) +
      DeferredSampling.mean (fun x => risk P (row x) (coins x) dummy (a x) false) := by
  let G := branch P cap (randomTester P row coins dummy a)
  have eq (b : Bool) : DeferredSampling.mean (fun x => risk P (row x) (coins x) dummy (a x) b) =
      Games.searchAdvantage (G b) := by
    unfold Games.searchAdvantage G branch risk
    rw [bind_mass, mean_expect]
    apply congrArg (expect _)
    funext ps
    let pub := fun i => (ps i).1
    unfold randomTester
    rw [point_sample, uniform_mass]
    apply congrArg DeferredSampling.mean
    funext x
    exact (point_exact P pub (row x pub) (coins x) dummy b (a x pub) ∅ ∅
      (Hist.empty : Counter u cap) (bounded x pub)).2.symm
  have ok := random_legal P hk cap row coins dummy a bounded
  rw [closed] at ok
  rw [eq, eq, closed]
  exact NoiseSigned.bit_exact G ok

end

variable {X : T → Type} [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)]
variable (μ : PMF T) (P : T → ExplicitPKE PK SK C M R)
    (hk : ∀ t, probFailure (P t).keygen = 0) (cap : ℕ)
    (row : ∀ t, X t → (Fin u → PK) → Row u M S) (coins : ∀ t, X t → Bits → R) (dummy : M)
    (a : ∀ t, X t → (Fin u → PK) → Flow u C S R)
    (bounded : ∀ t x pub, Quota (a t x pub) (fun _ => cap))
include hk bounded

/-- Every conditional CPA test is total, so their mixture is total. -/
theorem mixture_legal :
    (NoiseMixture.mixture μ (fun t => runROM (Games.indCPA (base (P t)) u cap
      (randomTester (P t) (row t) (coins t) dummy (a t))))) none = 0 := by
  rw [NoiseMixture.mixture, PMF.bind_apply, tsum_eq_zero_iff]
  intro t
  exact mul_eq_zero_of_right _ (random_legal (P t) (hk t) cap (row t) (coins t) dummy (a t) (bounded t))

variable [Fintype T] [Fintype PK] [Fintype SK]

/-- The exact branch difference survives averaging over both sources
of randomness. In particular, no test is chosen by its conditional sign. -/
theorem mixture_signed :
    mean μ (fun t => DeferredSampling.mean (fun x =>
      risk (P t) (row t x) (coins t x) dummy (a t x) true)) =
      2 * (((NoiseMixture.mixture μ (fun t => runROM (Games.indCPA (base (P t)) u cap
        (randomTester (P t) (row t) (coins t) dummy (a t))))) (some true)).toReal - 1/2) +
      mean μ (fun t => DeferredSampling.mean (fun x =>
        risk (P t) (row t x) (coins t x) dummy (a t x) false)) := by
  have h (t : T) := random_signed (P t) (hk t) cap (row t) (coins t) dummy (a t) (bounded t)
  simp_rw [h]
  rw [mean_add, mean_win]
  simp only [NoiseSigned.signed, NoiseMixture.atom, sub_eq_add_neg, mean_scale, mean_add, const_mean]

/-- Charge one normalized CPA advantage for the entire mixed game. -/
theorem mixture_le :
    mean μ (fun t => DeferredSampling.mean (fun x =>
      risk (P t) (row t x) (coins t x) dummy (a t x) true)) ≤
      2 * |((NoiseMixture.mixture μ (fun t => runROM (Games.indCPA (base (P t)) u cap
        (randomTester (P t) (row t) (coins t) dummy (a t))))) (some true)).toReal - 1/2| +
      mean μ (fun t => DeferredSampling.mean (fun x =>
        risk (P t) (row t x) (coins t x) dummy (a t x) false)) := by
  rw [mixture_signed μ P hk cap row coins dummy a bounded]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) le_rfl

end
end Frodo.Security.Figure5ResidualCPA
