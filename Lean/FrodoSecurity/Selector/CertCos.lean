import Selector.CertParams
import Selector.Envelope

/-! Upper endpoints for the 2048th roots of unity. The sole numerical data
are first-quadrant intervals. Check both endpoints by doubling each angle
until it is a multiple of π / 2. No transcendental approximation is trusted. -/
namespace Frodo.Security.Figure5Matching.Cert640

namespace Cosine

/-- At slot i, the low 60 bits are the lower endpoint and the next seven
bits give the interval width, both in units of 10⁻¹⁸. Generate the slots
in decreasing order of divisibility by 2, rounding each square root in the
half-angle formula down and up. The generator supplies a natural number.
The kernel checks the endpoints independently in all_checks and coarse. -/
private def intervals : ℕ := by
  run_tac
    let d : ℕ := 10^18
    let mut tab : Array (ℕ × ℕ) := Array.replicate 513 (0, 0)
    tab := tab.set! 0 (d, d)
    for b in [0:9] do
      let step := 2^(8-b)
      for t in [0:2^b] do
        let i := step * (2*t+1)
        let (l, h) := tab[min (2*i) (1024-2*i)]!
        let (a, c) := if 2*i ≤ 512 then (d+l, d+h) else (d-h, d-l)
        tab := tab.set! i (Nat.sqrt (d*a/2), Nat.sqrt (d*c/2) + 1)
    let data := tab.foldr (fun (l, h) word =>
      l + ((h-l) <<< 60) + (word <<< 67)) (0 : ℕ)
    Lean.Elab.Tactic.closeMainGoal `intervals (Lean.mkRawNatLit data)

private def chunk (i : ℕ) := (intervals >>> (i * 67)) % (2^67)
private def low (i : ℕ) := chunk i % (2^60)
private def high (i : ℕ) := low i + (chunk i >>> 60)
private def S : ℕ := scale * scale

/-- Integer checks for 2 cos(θ)² = 1 + cos(2θ). Beyond π/4 the doubled
angle is reflected back into [0, π/2], negating the cosine. -/
private def checks (i : ℕ) : Bool :=
  if 2*i ≤ 512 then
    decide (2 * low i ^ 2 ≤ S * (S + low (2*i)) ∧
      S * (S + high (2*i)) ≤ 2 * high i ^ 2)
  else
    decide (2 * low i ^ 2 + S * high (1024-2*i) ≤ S * S ∧
      S * S ≤ 2 * high i ^ 2 + S * low (1024-2*i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem all_checks : ∀ i : Fin 513, checks i.val = true := by
  decide +kernel

open Real

private noncomputable def ang (i : ℕ) : ℝ := 2 * π * i / grid
private def Good (i : ℕ) : Prop :=
  (low i : ℝ) ≤ S * cos (ang i) ∧ (S : ℝ) * cos (ang i) ≤ high i

private theorem quadrant (i : ℕ) (hi : i ≤ 512) : 0 ≤ cos (ang i) := by
  have le : (i : ℝ) ≤ 512 := by exact_mod_cast hi
  apply cos_nonneg_of_mem_Icc
  unfold ang grid
  norm_num
  constructor
  · exact le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0) (by positivity)
  · linarith [mul_le_mul_of_nonneg_left le pi_pos.le]

private theorem double (i : ℕ) :
    cos (ang (2*i)) = 2 * cos (ang i) ^ 2 - 1 := by
  rw [← cos_two_mul]
  congr 1
  unfold ang
  push_cast
  ring

private theorem reflect (i : ℕ) (hi : i ≤ 1024) :
    cos (ang (1024-i)) = -cos (ang i) := by
  rw [← cos_pi_sub]
  congr 1
  unfold ang grid
  rw [Nat.cast_sub hi]
  push_cast
  ring

private theorem bound_of_squares {l h s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hl : 2 * l ^ 2 ≤ s * (s + s * (2 * c ^ 2 - 1)))
    (hu : s * (s + s * (2 * c ^ 2 - 1)) ≤ 2 * h ^ 2) :
    l ≤ s*c ∧ s*c ≤ h := by
  constructor
  · exact le_of_sq_le_sq (by linarith only [hl]) (mul_nonneg hs hc)
  · exact le_of_sq_le_sq (by linarith only [hu]) hh

private def AtStep (s : ℕ) : Prop := ∀ i, i ≤ 512 → s ∣ i → Good i

private theorem halve (s : ℕ) (dv : 2*s ∣ 1024) (prev : AtStep (2*s)) : AtStep s := by
  intro i hi di
  have cs := all_checks ⟨i, by omega⟩
  change checks i = true at cs
  have sn := (Nat.cast_nonneg (α := ℝ) S)
  apply bound_of_squares sn (quadrant i hi) (Nat.cast_nonneg _)
  all_goals rw [← double]
  all_goals by_cases first : 2*i ≤ 512
  · simp only [checks, ite_eq_left first, decide_eq_true_eq] at cs
    have a : 2 * (low i : ℝ) ^ 2 ≤ S * ((S : ℝ) + low (2*i)) := by exact_mod_cast cs.1
    exact a.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (prev _ first (Nat.mul_dvd_mul_left 2 di)).1 _) sn)
  · simp only [checks, ite_eq_right first, decide_eq_true_eq] at cs
    have a : 2 * (low i : ℝ) ^ 2 + S * (high (1024-2*i) : ℝ) ≤ S * (S : ℝ) := by
      exact_mod_cast cs.1
    have ph := (prev (1024-2*i) (by omega) (Nat.dvd_sub dv (Nat.mul_dvd_mul_left 2 di))).2
    rw [reflect _ (by omega)] at ph
    linarith only [a, mul_le_mul_of_nonneg_left ph sn]
  · simp only [checks, ite_eq_left first, decide_eq_true_eq] at cs
    have a : (S : ℝ) * (S + (high (2*i) : ℝ)) ≤ 2 * (high i : ℝ) ^ 2 := by
      exact_mod_cast cs.2
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (prev _ first (Nat.mul_dvd_mul_left 2 di)).2 _) sn) a
  · simp only [checks, ite_eq_right first, decide_eq_true_eq] at cs
    have a : (S : ℝ) * S ≤ 2 * (high i : ℝ) ^ 2 + S * (low (1024-2*i) : ℝ) := by
      exact_mod_cast cs.2
    have ph := (prev (1024-2*i) (by omega) (Nat.dvd_sub dv (Nat.mul_dvd_mul_left 2 di))).1
    rw [reflect _ (by omega)] at ph
    linarith only [a, mul_le_mul_of_nonneg_left ph sn]

private theorem coarse : AtStep 512 := by
  intro i hi dv
  have cases : i = 0 ∨ i = 512 := by omega
  rcases cases with rfl | rfl
  · have e : low 0 = S ∧ high 0 = S := by decide +kernel
    simp [Good, ang, e.1, e.2]
  · have e : low 512 = 0 ∧ high 512 = 0 := by decide +kernel
    have eq : ang 512 = π / 2 := by unfold ang grid; push_cast; ring
    simp [Good, eq, e.1, e.2]

private theorem fine : AtStep 1 := by
  apply halve 1 (by decide)
  apply halve 2 (by decide)
  apply halve 4 (by decide)
  apply halve 8 (by decide)
  apply halve 16 (by decide)
  apply halve 32 (by decide)
  apply halve 64 (by decide)
  apply halve 128 (by decide)
  exact halve 256 (by decide) coarse

private def fold (k : ℕ) := min (k % grid) (grid - k % grid)

private theorem fold_le (k : ℕ) : fold k ≤ 1024 := by
  unfold fold grid
  omega

private theorem fold_eq (k : ℕ) : cos (ang (fold k)) = cos (ang k) := by
  have h : cos (ang k) = cos (ang (k % grid)) := by
    rw [← cos_add_nat_mul_two_pi (ang (k % grid)) (k / grid)]
    congr 1
    have e : ((k % grid : ℕ) : ℝ) + 2048 * ((k / grid : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.mod_add_div k grid
    unfold ang grid at *
    push_cast
    linarith only [congrArg (fun r : ℝ => r * π) e]
  rw [h]
  unfold fold
  rcases le_total (k % grid) (grid - k % grid) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ← cos_two_pi_sub (ang (k % grid))]
    congr 1
    unfold ang
    rw [Nat.cast_sub (Nat.mod_lt k (by decide : 0 < grid)).le]
    unfold grid
    push_cast
    ring

private theorem scale_pos : 0 < (scale : ℝ) := by
  exact_mod_cast (by decide : 0 < scale)

private def ceilQ (a : ℕ) : ℕ := (a + scale - 1) / scale

private theorem ceilQ_bound (a : ℕ) : a ≤ scale * ceilQ a := by
  have h := Nat.lt_div_mul_add (a := a + scale - 1) (b := scale) (by decide)
  unfold ceilQ scale at *
  omega

end Cosine

open Cosine

/-- Certified upper endpoint for the real part of the kth 2048th root
of unity, scaled by 10⁹. -/
def cosHi (k : ℕ) : ℤ :=
  let i := fold k
  if i ≤ 512 then (ceilQ (high i) : ℤ) else -((low (1024-i) / scale : ℕ) : ℤ)

theorem cos_bound (k : ℕ) :
    Real.cos (2*Real.pi*(k:ℝ)/grid) ≤ (cosHi k : ℝ)/scale := by
  change Real.cos (ang k) ≤ _
  rw [← fold_eq k]
  apply (le_div_iff₀ scale_pos).mpr
  apply le_of_mul_le_mul_left _ scale_pos
  have e : (S : ℝ) = (scale : ℝ) * scale := by simp [S]
  by_cases h : fold k ≤ 512
  · have ub := (fine (fold k) h (one_dvd _)).2
    have rd : (high (fold k) : ℝ) ≤ (scale : ℝ) * ceilQ (high (fold k)) := by
      exact_mod_cast ceilQ_bound (high (fold k))
    simp only [cosHi, ite_eq_left h, Int.cast_natCast]
    rw [e] at ub
    linarith only [ub, rd]
  · have ho := fold_le k
    have lb := (fine (1024-fold k) (by omega) (one_dvd _)).1
    have rd : (scale : ℝ) * ((low (1024-fold k) / scale : ℕ) : ℝ) ≤ (low (1024-fold k) : ℝ) := by
      exact_mod_cast Nat.mul_div_le (low (1024-fold k)) scale
    simp only [cosHi, ite_eq_right h, Int.cast_neg, Int.cast_natCast]
    rw [e, reflect _ ho] at lb
    linarith only [lb, rd]

end Frodo.Security.Figure5Matching.Cert640
