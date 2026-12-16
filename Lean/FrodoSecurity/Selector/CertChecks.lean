import Selector.CertSquare
import Selector.CertMoment

/-! Ten distinct moment bounds cover the nineteen innermost frequencies.
For every other frequency the direct average suffices. -/
namespace Frodo.Security.Figure5Matching.Cert640
open GHS25.Selector GHS25.Selector.Shift
open scoped GHS25.Selector.Shift.Frodo
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

open Finset

/-- Upper bounds for the 433rd roots in units of 10⁻⁹. -/
def normNum (t : ℕ) : ℕ :=
  [1069651000,1069288520,1068220260,1066469340,1064044080,
   1060951910,1057202420,1052806540,1047776520,1042126220][t]?.getD 0

theorem check_moment : ∀ t : Fin 10, momentOK t.val (row t.val) (normNum t.val) = true := by
  decide +kernel

theorem check_total : totalOK (fun t => row t 1) normNum = true := by
  decide +kernel

private def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumN f k + f k

private def direct (d : ℕ) : ℕ :=
  sumN (fun i => cnt (ix i).natAbs * row d (ix i).natAbs) 25

private theorem check_tail : ∀ t : Fin 55,
    direct (t.val + 10) ≤ 65536*1036000000 ∧ row (t.val + 10) 1 ≤ 2*scale := by
  decide +kernel

private theorem tail (d : ℕ) (h : 10 ≤ d) :
    direct d ≤ 65536*1036000000 ∧ row d 1 ≤ 2*scale := by
  by_cases hd : d ≤ 64
  · have p := check_tail ⟨d-10, by omega⟩
    simpa only [Nat.sub_add_cancel h] using p
  · have eq : row d = row 64 := by
      funext x
      simp [row, show ¬d<64 by omega]
    unfold direct
    rw [eq]
    exact check_tail ⟨54,by decide⟩

private theorem sumN_cast (f : ℕ → ℕ) (n : ℕ) :
    (sumN f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => rw [sumN, Nat.cast_add, ih, sum_range_succ]

theorem tail_one (j : Fin grid) (h : 10 ≤ distFreq j) :
    Envelope.magnitude χ.mass lift tilt (Envelope.root grid) j 1 ≤ 2 := by
  apply (at_mag j 1 (by decide)).trans
  apply (div_le_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
  exact_mod_cast (tail _ h).2

theorem tail_avg (j : Fin grid) (h : 10 ≤ distFreq j) :
    (∑ y, χ.mass y * Envelope.mark χ.mass lift tilt (Envelope.root grid) j y)
      ≤ (1036000000:ℝ)/scale := by
  rw [sum_support _ (by intro a ha; simp [ha])]
  have bound : (direct (distFreq j):ℝ) ≤ 65536*1036000000 := by
    exact_mod_cast (tail _ h).1
  calc
    _ ≤ (direct (distFreq j):ℝ)/(65536*scale) := by
      rw [direct, sumN_cast, sum_div]
      refine sum_le_sum fun i hi => ?_
      have m := mul_le_mul_of_nonneg_left (mark_at j i (mem_range.mp hi)) (χ.nonneg (ix i))
      rw [mass_ix i (mem_range.mp hi)]
      rwa [mass_ix i (mem_range.mp hi), div_mul_div_comm, ← Nat.cast_mul] at m
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by unfold scale; positivity) (by unfold scale; positivity)]
      linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg scale)]

end
end Frodo.Security.Figure5Matching.Cert640
