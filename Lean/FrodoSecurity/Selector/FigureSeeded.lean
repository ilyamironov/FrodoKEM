import Selector.Frodo

/-!
# Public selection with a seeded Frodo matrix

Fix any map from a uniform seed to a design matrix. For a shared
matrix-seed hash h, the map may be z ↦ Gen (h z), where z is the
master seed. The public rule can use h z as its displayed seed. All
eight columns for a user share a design, and distinct users may have
equal designs. The distinguishing gaps are for this same seed law.
-/

open Frodo.Algebraic Frodo.Security
noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {D B n L : ℕ} {I Z : Type} [Fintype I]

/-- A public rule may select at most one user, or abstain. -/
structure SeedRule (I Z : Type) [Fintype I] (D n : ℕ) where
  choose : (I → Z) → (I × Fin 8 → Fin n → Residue D) → I → ℝ
  nonneg : ∀ z Y i, 0 ≤ choose z Y i
  total : ∀ z Y, ∑ i, choose z Y i ≤ 1

def SeedRule.experiment (Q : SeedRule I Z D n) (A : Z → Design (Residue D) n)
    (χ : Law (Residue D)) :
    Experiment I (Fin 8) Z (Tape (Residue D) n) (Fin n → Residue D) where
  χ := χ.iid (Fin (n+n))
  φ z := response (A z)
  choose := Q.choose
  choose_nonneg := Q.nonneg
  choose_total := Q.total

variable [Fintype Z] [Nonempty Z]

/-- Absolute acceptance gap between (z, A(z)s + e) and (z, y).
Both secret and error use the ordinary coefficient law. -/
def seedColumnGap (A : Z → Design (Residue D) n) (χ : Law (Residue D))
    (T : Z → PKE.Vec D n → ℝ) : ℝ :=
  |(Law.uniform Z).avg (fun z =>
    (χ.iid (Fin n)).avg fun s => (χ.iid (Fin n)).avg fun e => T z (PKE.colFrom (A z) s e)) -
    (Law.uniform Z).avg (fun z => (Law.uniform (PKE.Vec D n)).avg (T z))|

variable {χ : Law (Residue D)} (Q : SeedRule I Z D n) (A : Z → Design (Residue D) n)

theorem SeedRule.gap_eq (symm : ∀ x, χ.mass (-x) = χ.mass x)
    (T : Z → PKE.Vec D n → ℝ) :
    (Q.experiment A χ).gap T = seedColumnGap A χ T := by
  unfold Experiment.gap seedColumnGap
  simp only [SeedRule.experiment]
  rw [Law.avg_comm]
  simp_rw [signed_sample χ symm, signed_response]

variable [Nonempty I] [DecidableEq I] {e : ℝ}

theorem SeedRule.tests (F : Certificate χ (Fintype.card I) B L)
    (plain : seedColumnGap A χ (Q.experiment A χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, seedColumnGap A χ
      ((Q.experiment A χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    Tests (Q.experiment A χ) (F.estimate n) e where
  law := rfl
  additive z := response_add (A z)
  plain := (Q.gap_eq A F.symm _).trans_le plain
  shifted j hj := (Q.gap_eq A F.symm _).trans_le (shifted j hj)

/-- The fresh selected error for an arbitrary deterministic generator.
The shifted tests change the computation on the challenge, preserving
the input distribution in both one-column experiments. -/
theorem selected_rate_seeded_lwe (F : Certificate χ (Fintype.card I) B L)
    (plain : seedColumnGap A χ (Q.experiment A χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, seedColumnGap A χ
      ((Q.experiment A χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    (Q.experiment A χ).risk (p χ B) ≤
      (1 + 2 * Fintype.card I * e) * (F.estimate n).delta :=
  fresh (Q.tests A F plain shifted) (p χ B) (p_row χ B)

end GHS25.Selector.Shift.Frodo
