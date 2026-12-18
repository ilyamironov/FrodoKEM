import ShiftMoment
import StandardDLWE

/-! One normal-form test. The fair coin is the entire randomization between
two branches, and the response is shifted by independent draws from one law.
In particular, `w`, `c` and `α` are not inputs to the distinguisher. -/
open Frodo.Algebraic Frodo.Security
namespace GHS25.Selector.OneShift
open Shift Shift.Law Shift.Frodo
open scoped Classical
noncomputable section

section Selector
variable {H X I M Y : Type} [Fintype H] [Fintype X] [Fintype I] [Fintype M]
    [Fintype Y] [Nonempty I] [Nonempty M] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup Y] {m : ℕ}
    (μ : Law H) (E : H → Experiment I (Fin 8) M (Fin m → X) Y) (χ ν : Law X)

/-- Heads: accept a target hit on the shifted response. Tails: accept a
miss on the original response. Each branch runs just one copy of the selector. -/
def coin (a : H) (z : M) (y : Y) : ℝ :=
  ((E a).shiftedTest (ν.iid (Fin m)) z y + 1 - (E a).test z y) / 2

omit [Fintype H] [Fintype Y] [AddCommGroup X] in
theorem coin_bounds (a : H) (z : M) (y : Y) :
    0 ≤ coin E ν a z y ∧ coin E ν a z y ≤ 1 := by
  have h : 0 ≤ (E a).shiftedTest (ν.iid (Fin m)) z y ∧
      (E a).shiftedTest (ν.iid (Fin m)) z y ≤ 1 := avg_bounds _ fun _ => (E a).test_bounds _ _
  have ordinary := (E a).test_bounds z y
  unfold coin
  constructor <;> linarith

open private avg_pair shift_mass from Selector.ColumnContrast

/-- The absolute difference is outside the entire public setup average.
The uniform response is translation invariant; the real branch convolves χ,
not the input law of the DLWE game, with ν. -/
theorem coin_gap (law : ∀ a, (E a).χ = χ.iid (Fin m))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d) :
    jointGap μ E (coin E ν) =
      |(∑ v, (∏ i, conv χ.mass ν.mass (v i)) * μ.avg (fun a => (E a).K v)) -
        μ.avg (fun a => (E a).χ.avg (E a).K)| / 2 := by
  unfold jointGap coin
  simp only [avg_pair, Experiment.shifted_uniform]
  rw [shift_mass μ E χ ν law additive]
  unfold Experiment.K
  have halves (p q t : ℝ) : |(p+1-q)/2 - (t+1-t)/2| = |p-q|/2 := by
    rw [show (p+1-q)/2 - (t+1-t)/2 = (p-q)/2 by ring, abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact halves _ _ _

theorem selected_mass (law : ∀ a, (E a).χ = χ.iid (Fin m))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d) :
    ∑ v, (∏ i, conv χ.mass ν.mass (v i)) * μ.avg (fun a => (E a).K v) ≤
      1/(Fintype.card I:ℝ) + 2 * jointGap μ E (coin E ν) := by
  have ordinary : μ.avg (fun a => (E a).χ.avg (E a).K) ≤ 1 / (Fintype.card I : ℝ) :=
    (μ.avg_mono fun a => (E a).ordinary_le).trans_eq (μ.avg_const _)
  rw [coin_gap μ E χ ν law additive, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact sub_le_iff_le_add'.mp ((sub_le_sub_left ordinary _).trans (le_abs_self _))

theorem fresh (F : Parameters X) (law : ∀ a, (E a).χ = χ.iid (Fin m))
    (additive : ∀ a z x d, (E a).φ z (x+d) = (E a).φ z x + (E a).φ z d)
    (r : (Fin m → X) → ℝ) (p : Tapes I X m → I → ℝ)
    (hp : ∀ t i, p t i ≤ 8 * ∑ c, r (t (i,c))) :
    μ.avg (fun a => (E a).risk p) ≤
      F.price χ (Fintype.card I) r (jointGap μ E (coin E F.ν)) := by
  let K := fun x => μ.avg fun a => (E a).K x
  have hk (x) : 0 ≤ K x ∧ K x ≤ 1 := μ.avg_bounds fun a => (E a).K_bounds x
  have hu : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (μ.avg_mono fun a => (E a).risk_le χ (law a) r p hp).trans
  simp only [← mul_avg, avg_sum, ← avg_mul]
  exact F.bound χ K r hk hu (selected_mass μ E χ F.ν law additive)
end Selector

section Column
variable {H S Z : Type} [Fintype H] [Fintype S] [DecidableEq S] [Fintype Z] [Nonempty Z]
  (μ : Law H) (h : H → Z → S) {D n u : ℕ} [NeZero u]
  (Q : H × (S → Design (Residue D) n) → SeedRule (Fin u) Z D n)
  (χ ν : Law (Residue D))
local notation "experiments" => (fun w : H × (S → Design (Residue D) n) =>
  SeedRule.experiment (Q w) (fun z => Prod.snd w (h (Prod.fst w) z)) χ)

/-- No seed or secret input. `plant` samples the random oracle consistently,
including when other keys use the target's matrix seed. -/
def test (A : Design (Residue D) n) (y : PKE.Vec D n) : ℝ :=
  plant μ h (coin experiments ν) A y

theorem test_bounds (A : Design (Residue D) n) (y : PKE.Vec D n) :
    0 ≤ test μ h Q χ ν A y ∧ test μ h Q χ ν A y ≤ 1 :=
  plant_bounds μ h _ (coin_bounds experiments ν) A y

/-- The game is normal-form DLWE with the original secret and error law χ.
The test `test μ h Q χ F.ν` is explicit, even when the moment is zero. -/
theorem selected_rate (B : ℕ) (symm : ∀ x, χ.mass (-x) = χ.mass x) (F : Parameters (Residue D)) :
    (matrixSetup μ S (Design (Residue D) n)).avg (fun w =>
      ((Q w).experiment (fun z => w.2 (h w.1 z)) χ).risk (Shift.Frodo.p χ B)) ≤
    F.price χ u (cellRate (n:=n) χ (decode D B)) (columnGap χ (test μ h Q χ F.ν)) := by
  have bound := fresh (matrixSetup μ S (Design (Residue D) n)) experiments χ F
    (fun _ => rfl) (fun w z => response_add (w.2 (h w.1 z))) _ (Shift.Frodo.p χ B) (p_row χ B)
  rw [jointGap_eq_columnGap μ h Q symm, Fintype.card_fin] at bound
  exact bound
end Column
end
end GHS25.Selector.OneShift
