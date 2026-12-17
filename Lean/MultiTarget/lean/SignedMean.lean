import Signed

/-! Averaging the signed detection advantage. The setup may be held fixed
    throughout. The salts can affect every probe, the entire plan, and both
    programmed experiments. The only salt statistic needed is the mean
    size of the largest equal-salt bucket. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Signed
open Frodo Figure5MixtureSecurity SHAKEMatrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {I J M H S R W C : Type} [Fintype I] [Fintype J] [Fintype M] [Nonempty M]
    [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] [Fintype W] [Nonempty W]
    {msg : H → J → M} {q : ℕ}
    (c : ∀ (s : J → S) (_ : W) (_ : J → C),
      Control.Compiled I J M H msg q (2 * occupancy (fun _ : J => ()) s))
    (left right : (J → M) → (J → R) → H)
    (ct : (J → M) → (J → R) → J → C)

def avgGap :=
  mean (flat (J → M)) fun m => mean (flat (J → S)) fun s =>
    mean (flat (J → R)) fun r => mean (flat W) fun w =>
      gap (c s w (ct m r)) (left m r) (right m r)

def avgTest (mode : Public.Mode) :=
  mean (flat (J → M)) fun m => mean (flat (J → S)) fun s =>
    mean (flat (J → R)) fun r => mean (flat W) fun w =>
      signed (c s w (ct m r)).plan m mode

private theorem averaged (mode : Public.Mode) (a b : ℝ) (hb : 0 ≤ b)
    (step : ∀ (m : J → M) (s : J → S) (r : J → R) (w : W),
      2 * gap (c s w (ct m r)) (left m r) (right m r) ≤
        a * signed (c s w (ct m r)).plan m mode +
        b * occupancy (fun _ : J => ()) s) :
    2 * avgGap c left right ct ≤ a * avgTest c ct mode + b * Public.tau J S := by
  have cost : mean (flat (J → S)) (fun s => (occupancy (fun _ : J => ()) s : ℝ)) ≤
      Public.tau J S := by
    rw [Public.uniform_mean]
    exact occupancy_mean (fun _ : J => ()) S
  have bound := mean_mono (flat (J → M)) (fun m _ =>
    mean_mono (flat (J → S)) (fun s _ =>
      mean_mono (flat (J → R)) (fun r _ =>
        mean_mono (flat W) (fun w _ => step m s r w))))
  simp only [mean_add, mean_scale, const_mean] at bound
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost hb))

theorem rates (l : ∀ m r, msg (left m r) = m) (rgt : ∀ m r, msg (right m r) = m)
    (L : ℕ) (hL : 1 ≤ L) (size : 2*q ≤ L^2) :
    2 * avgGap c left right ct ≤ min
      (2*q*avgTest c ct .once + 32*(q:ℝ)^2*Public.tau J S / Fintype.card M)
      (4*avgTest c ct (.amplified L hL) +
        64*((4*(L:ℝ)^2-1)/3)*q*Public.tau J S / Fintype.card M) := by
  have K : 0 ≤ (4*(L:ℝ)^2-1)/3 := by
    have l' : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  apply le_min
  · apply le_trans _ (le_of_eq (show 2*q*avgTest c ct .once +
        (32*(q:ℝ)^2 / Fintype.card M)*Public.tau J S = _ by ring))
    apply averaged c left right ct .once _ _ (by positivity)
    intro m s r w
    have h := once (c s w (ct m r)) (left m r) (right m r)
      ((l m r).trans (rgt m r).symm)
    rw [l m r] at h
    apply h.trans_eq
    push_cast
    ring
  · apply le_trans _ (le_of_eq (show 4*avgTest c ct (.amplified L hL) +
        (64*((4*(L:ℝ)^2-1)/3)*q / Fintype.card M)*Public.tau J S = _ by ring))
    apply averaged c left right ct (.amplified L hL) _ _ (by positivity)
    intro m s r w
    have h := amplified (c s w (ct m r)) (left m r) (right m r)
      ((l m r).trans (rgt m r).symm) L hL size
    rw [l m r] at h
    apply h.trans_eq
    push_cast
    ring

end
end Frodo.Security.QuantumPuncture.Rewind.Signed
