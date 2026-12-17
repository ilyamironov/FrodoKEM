import ControlAPI

/-! Keep the sign of the monitor score until after averaging over the
    public keys and all other shared setup. This produces a single
    left/right CPA adversary with its message tape chosen independently
    of the challenger's coins. -/

namespace Frodo.Security.QuantumPuncture.Rewind.Signed
open Frodo Figure5MixtureSecurity SHAKEMatrix
open private Trial.controlled from SecurityProofs.Quantum.RewindTransfer
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {I J M H : Type} [Fintype I] [Fintype J] [Fintype M] [Nonempty M]
    {msg : H → J → M} {q k : ℕ} (c : Control.Compiled I J M H msg q k)
    (h₁ h₂ : H)

def gap := |c.score h₁ - c.score h₂| / 2

theorem gap_nonneg : 0 ≤ gap c h₁ h₂ := by unfold gap; positivity

def signed (P : Public.Plan I J M) (m : J → M) (mode : Public.Mode) :=
  Hybrid.win (Public.readout P m mode) -
    mean (flat (J → M)) (fun m' => Hybrid.win (Public.readout P m' mode))

variable (eq : msg h₁ = msg h₂)

private def trial (eq : msg h₁ = msg h₂) : Trial I J M where
  left := c.run h₁
  right := c.run h₂
  probes := c.plan.probes
  tape := msg h₁
  eligible := fun _ => true
  E := c.plan.event
  x := c.plan.input
  unit := c.plan.unit
  left_match _ := c.agree h₁
  right_match _ := by rw [eq]; exact c.agree h₂

private theorem budget_le (ps : List (Probe I J M)) (hc : ∀ p ∈ ps, p.cost ≤ k) :
    budget ps ≤ ps.length*k := by
  induction ps with
  | nil => simp [budget]
  | cons p ps ih =>
    change p.cost + budget ps ≤ _
    rw [List.length_cons, Nat.add_mul, one_mul, Nat.add_comm (ps.length*k)]
    exact Nat.add_le_add (hc p List.mem_cons_self)
      (ih fun t ht => hc t (List.mem_cons_of_mem _ ht))

include eq

private theorem score_eq (mode : Public.Mode) :
    signed c.plan (msg h₁) mode =
      (trial c h₁ h₂ eq).test mode.score (msg h₁) - (trial c h₁ h₂ eq).dummy mode.score := by
  simp only [signed,Public.uniform_mean,Public.readout_probability,Trial.dummy,
    Trial.test,Trial.hit,trial,Public.Plan.steps,ite_true]

private theorem bound (mode : Public.Mode) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (low : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → min (1/2) (q*p) ≤ A*mode.score p)
    (high : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → mode.score p ≤ B*p) :
    2 * gap c h₁ h₂ ≤
      2*A*(signed c.plan (msg h₁) mode + B*(8*(q:ℝ)*k / Fintype.card M)) := by
  let t := trial c h₁ h₂ eq
  have depth : t.probes.length ≤ q := c.length.le
  have h := Trial.controlled t depth mode.score A low
  have cost : (budget t.probes:ℝ) ≤ q*(k:ℝ) := by
    exact_mod_cast (budget_le c.plan.probes c.cost).trans (Nat.mul_le_mul_right k c.length.le)
  have dummy : t.dummy mode.score ≤ B * (8*(q:ℝ)*k / Fintype.card M) := by
    apply (t.independent_test mode.score B hb high).trans
    rw [mul_assoc (8:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by norm_num))
        (Nat.cast_nonneg _)) hb
  rw [score_eq c h₁ h₂ eq, mul_assoc (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change t.gap ≤ A * (t.test mode.score t.tape - t.dummy mode.score + _)
  apply h.trans
  exact mul_le_mul_of_nonneg_left (by linarith only [dummy]) ha

theorem once :
    2 * gap c h₁ h₂ ≤
      2*q*signed c.plan (msg h₁) .once + 16*(q:ℝ)^2*k / Fintype.card M := by
  apply (bound c h₁ h₂ eq .once q 1 (Nat.cast_nonneg _) zero_le_one
    (fun p _ _ => min_le_right _ _) (fun _ _ _ => by simp [Public.Mode.score])).trans_eq
  ring

theorem amplified (L : ℕ) (hL : 1 ≤ L) (size : 2*q ≤ L^2) :
    2 * gap c h₁ h₂ ≤ 4*signed c.plan (msg h₁) (.amplified L hL) +
      32*((4*(L:ℝ)^2-1)/3)*q*k / Fintype.card M := by
  have h := RewindAmplify.success_bounds L hL (2*q) (by exact_mod_cast size)
  have low (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
      min (1/2) (q*p) ≤ 2*RewindAmplify.success L p := by
    have hp := (h p h₀ h₁).1
    rcases le_total 1 (2*(q:ℝ)*p) with e | e
    · rw [min_eq_left e] at hp
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right e] at hp
      exact (min_le_right _ _).trans (by linarith)
  have hk : 0 ≤ (4*(L:ℝ)^2-1)/3 := by
    have l : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  apply (bound c h₁ h₂ eq (.amplified L hL) 2 _ (by norm_num)
    hk low (fun p h₀ h₁ => (h p h₀ h₁).2)).trans_eq
  ring

end
end Frodo.Security.QuantumPuncture.Rewind.Signed
