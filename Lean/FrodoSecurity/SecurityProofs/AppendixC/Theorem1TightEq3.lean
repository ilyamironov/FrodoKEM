import SecurityProofs.AppendixC.Lemma4Tight
import SecurityProofs.Shared.Renyi

/-! # Tight multi-user Theorem 1 for key-tagged salted FO

The transform tags the final hash `F(pk, m, ct)` in U. ST still uses
`G(m, salt)`, whereas GHS25 also includes the public key in coin derivation.
For this variant, `tight_eq3_same_law` combines the simultaneous solver of
Lemma 4 with the recovery and overlap tests of Lemma 2. Each test uses
the original number of users and challenges. The claims concern advantage
and oracle counts. They give no bound on local computation.

The distribution-switch version of Equation (3) is **conditional**.
Its hypotheses `hreprP` and `hreprQ` must identify the two OW-PCA success
probabilities with expectations of one kernel on tapes of `s` independent
draws. The abstract laws `P` and `Q` have no other link to the two schemes.
This module proves the resulting inequality using `Renyi.lemma3`. It does
not supply such a representation or a draw count for Frodo, where a model
of this kind must account for public access to the expansion inputs. -/

namespace Frodo.Security.Theorem1TightEq3
open OracleComp Games USimulation Lemma4Tight
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

variable {PK SK C M Salt R K X : Type}
variable [Fintype PK] [Fintype SK] [Fintype C] [Fintype M] [Fintype Salt] [Fintype R] [Fintype K]
variable [Nonempty M] [Nonempty Salt] [Nonempty R] [Nonempty K]
variable [DecidableEq PK] [DecidableEq C] [DecidableEq M] [DecidableEq Salt] [DecidableEq R]
variable [SelectableType R] [SelectableType K]
variable [∀ j, SelectableType ((TagOracles PK M Salt C R K).range j)]
variable [∀ j, SelectableType ((STU.Oracles M Salt C R K).range j)]

/-- Corollary 1 (Glabush et al., Appendix C.1): Rényi distribution substitution
for any `OW_{cap, u}-PCA` experiment whose winning probability under distribution
`μ` is the expectation of a `[0, 1]`-valued kernel over `s` iid draws from `μ`. -/
theorem owPCA_renyi_substitution {u : ℕ}
    (P Q : X → ℝ) (a : ℝ) (ha : 1 < a) (s : ℕ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hP : HasSum P 1) (hQ : HasSum Q 1) (hac : ∀ x, Q x = 0 → P x = 0)
    (hm : Summable (fun x => Q x * (P x / Q x) ^ a))
    (pkeP pkeQ : STU.Base PK SK C M R) (cap : ℕ)
    (B : Lemma2.Attacker u PK M Salt C R)
    (win : (Fin s → X) → ℝ) (hw : ∀ t, 0 ≤ win t) (hw1 : ∀ t, win t ≤ 1)
    (hreprP : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeP) u cap
      (fun pub => STSecret.withG (B pub)))) = ∑' t, Renyi.tapeMass s P t * win t)
    (hreprQ : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeQ) u cap
      (fun pub => STSecret.withG (B pub)))) = ∑' t, Renyi.tapeMass s Q t * win t) :
    searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeP) u cap
      (fun pub => STSecret.withG (B pub)))) ≤
    (searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeQ) u cap
      (fun pub => STSecret.withG (B pub)))) *
      Real.exp ((s : ℝ) * Renyi.fullDivergence P Q a)) ^ (1 - 1 / a) := by
  rw [hreprP, hreprQ]
  exact Renyi.lemma3 s P Q a ha hp hq hP hQ hac hm win hw hw1

/-- Conditional form of Equation (3). Given the two shared-kernel
identities, evaluate both explicit IND-CPA tests under `pkeQ` and apply
the Rényi inequality to the OW-PCA success term. -/
theorem tight_eq3_distribution_switch {u : ℕ} [NeZero u]
    (P Q : X → ℝ) (a : ℝ) (ha : 1 < a) (s : ℕ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hP : HasSum P 1) (hQ : HasSum Q 1) (hac : ∀ x, Q x = 0 → P x = 0)
    (hm : Summable (fun x => Q x * (P x / Q x) ^ a))
    (pkeP pkeQ : STU.Base PK SK C M R)
    (totP : probFailure pkeP.keygen = 0) (totQ : probFailure pkeQ.keygen = 0)
    (cap qG qF qD : ℕ) (dummy : M) (A : Lemma4Tight.Attack u PK M Salt C R K)
    (hg : ∀ pub, Within Lemma4Tight.gCost (A pub) qG)
    (hf : ∀ pub, Within Lemma4Tight.fCost (A pub) qF)
    (hd : ∀ pub, Within Lemma4Tight.dCost (A pub) qD)
    (salts : (u * cap) ^ 2 ≤ Fintype.card Salt)
    (legal : probFailure (runROM (Games.indCCA (Lemma4Tight.uTagged pkeP) u cap A)) = 0)
    (win : (Fin s → X) → ℝ) (hw : ∀ t, 0 ≤ win t) (hw1 : ∀ t, win t ≤ 1)
    (hreprP : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeP) u cap
      (fun pub => STSecret.withG (Lemma4Tight.tightSolver (K := K) cap dummy A pub)))) =
      ∑' t, Renyi.tapeMass s P t * win t)
    (hreprQ : searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeQ) u cap
      (fun pub => STSecret.withG (Lemma4Tight.tightSolver (K := K) cap dummy A pub)))) =
      ∑' t, Renyi.tapeMass s Q t * win t) :
    let solver := Lemma4Tight.tightSolver (K := K) cap dummy A
    indAdvantage (runROM (Games.indCCA (Lemma4Tight.uTagged pkeP) u cap A)) legal ≤
      (((if qF = 0 then 0 else ((qG + qF + u * cap : ℕ) : ℝ) * u * (STSecret.oneKeyFailure pkeQ totQ).toReal) +
        6 * ((max 1 (qG + qF) : ℕ) : ℝ) / Fintype.card M +
        1 / (Fintype.card Salt : ℝ) ^ 2 +
        (cap : ℝ) / Fintype.card M +
        (indAdvantage (Lemma2.experiment pkeQ cap (Lemma2.winTest pkeQ cap solver dummy))
            (Lemma2.winTest_total pkeQ totQ cap solver dummy) +
         indAdvantage (Lemma2.experiment pkeQ cap (Lemma2.hitTest pkeQ cap solver dummy))
            (Lemma2.hitTest_total pkeQ totQ cap solver dummy))) *
        Real.exp ((s : ℝ) * Renyi.fullDivergence P Q a)) ^ (1 - 1 / a) +
      (qF : ℝ) / Fintype.card M +
      ((u : ℝ) * (cap.choose 2 : ℝ) + (cap : ℝ) * (qD : ℝ)) /
        ((Fintype.card M : ℝ) * Fintype.card Salt) +
      ((u * cap : ℕ) : ℝ) * (STSecret.oneKeyFailure pkeP totP).toReal +
      Lemma4Tight.pkCollision pkeP u := by
  have hstep3 := Lemma4Tight.tight_multiuser_owPCA (K := K) pkeP totP cap qF qD dummy A hf hd legal
  have hstep2 := owPCA_renyi_substitution (K := K) P Q a ha s hp hq hP hQ hac hm pkeP pkeQ cap
    (Lemma4Tight.tightSolver (K := K) cap dummy A) win hw hw1 hreprP hreprQ
  have hstep1 := Lemma2.paper_bound_salted (K := K) pkeQ totQ u cap qG qF dummy
    (Lemma4Tight.tightSolver (K := K) cap dummy A)
    (Lemma4Tight.tightSolver_hashCost (K := K) cap qG dummy A hg)
    (Lemma4Tight.tightSolver_pcoCost (K := K) cap qF dummy A hf) salts
  dsimp only at hstep1 ⊢
  have hexp_nn : 0 ≤ 1 - 1 / a := by
    have ha0 : 0 < a := lt_trans zero_lt_one ha
    have hinv : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha
    linarith
  have hq_nn : 0 ≤ searchAdvantage (runROM (Games.owPCA (STU.st (K := K) pkeQ) u cap
      (fun pub => STSecret.withG (Lemma4Tight.tightSolver (K := K) cap dummy A pub)))) :=
    ENNReal.toReal_nonneg
  refine hstep3.trans (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left (hstep2.trans ?_) _) _) _) _)
  exact Real.rpow_le_rpow (mul_nonneg hq_nn (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le) hexp_nn

/-- Same-law tagged CCA bound without a representation hypothesis.
The two IND-CPA terms are the recovery and overlap tests of `tightSolver`. -/
theorem tight_eq3_same_law {u : ℕ} [NeZero u]
    (P : STU.Base PK SK C M R) (total : probFailure P.keygen = 0)
    (cap qG qF qD : ℕ) (dummy : M) (A : Lemma4Tight.Attack u PK M Salt C R K)
    (hg : ∀ pub, Within Lemma4Tight.gCost (A pub) qG)
    (hf : ∀ pub, Within Lemma4Tight.fCost (A pub) qF)
    (hd : ∀ pub, Within Lemma4Tight.dCost (A pub) qD)
    (salts : (u * cap) ^ 2 ≤ Fintype.card Salt)
    (legal : probFailure (runROM (Games.indCCA (Lemma4Tight.uTagged P) u cap A)) = 0) :
    let solver := Lemma4Tight.tightSolver (K := K) cap dummy A
    indAdvantage (runROM (Games.indCCA (Lemma4Tight.uTagged P) u cap A)) legal ≤
      (indAdvantage (Lemma2.experiment P cap (Lemma2.winTest P cap solver dummy))
          (Lemma2.winTest_total P total cap solver dummy) +
       indAdvantage (Lemma2.experiment P cap (Lemma2.hitTest P cap solver dummy))
          (Lemma2.hitTest_total P total cap solver dummy)) +
      (6 * ((max 1 (qG + qF) : ℕ) : ℝ) + (qF : ℝ) + (cap : ℝ)) / Fintype.card M +
      1 / (Fintype.card Salt : ℝ) ^ 2 +
      ((u : ℝ) * (cap.choose 2 : ℝ) + (cap : ℝ) * (qD : ℝ)) /
        ((Fintype.card M : ℝ) * Fintype.card Salt) +
      (((u * cap : ℕ) : ℝ) + (if qF = 0 then 0 else ((qG + qF + u * cap : ℕ) : ℝ) * u)) *
        (STSecret.oneKeyFailure P total).toReal +
      Lemma4Tight.pkCollision P u :=
  Lemma4Tight.tight_multiuser_base_IND (K := K) P total cap qG qF qD dummy A hg hf hd salts legal

end
end Frodo.Security.Theorem1TightEq3
