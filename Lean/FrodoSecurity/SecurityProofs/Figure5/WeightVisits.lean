import SecurityProofs.Figure5.ResidualFlow

/-! Public selection for the classical Figure 5 simulation. The public
trajectory never tests whether a decryption failed. It continues after
overlaps and counts repeats, both of which can only increase the charge. -/
namespace Frodo.Security.Figure5Matching
open DeferredSampling
open scoped Classical
noncomputable section

variable {u n g d : ℕ} {M S R C : Type}

/-- On distinct digests each well-formed query identifies at most one user. -/
def owner (row : Row u M S) (x : Bits) : Option (Fin u) :=
  if h : ∃ i m s, row i m s = x then some h.choose else none

def ownerCost (rate : Fin u → ℝ) (row : Row u M S) (x : Bits) : ℝ :=
  (owner row x).elim 0 rate

theorem ownerCost_of_row (rate : Fin u → ℝ) (row : Row u M S)
    (inj : ∀ i m s j n t, row i m s = row j n t → i = j ∧ m = n ∧ s = t)
    (i : Fin u) (m : M) (s : S) : ownerCost rate row (row i m s) = rate i := by
  have h : ∃ j n t, row j n t = row i m s := ⟨i,m,s,rfl⟩
  obtain ⟨n,t,eq⟩ := h.choose_spec
  simp only [ownerCost, owner, dite_eq_left h, (inj _ _ _ _ _ _ eq).1]
  rfl

theorem ownerCost_nn (rate : Fin u → ℝ) (row : Row u M S) (x : Bits) (h : ∀ i, 0 ≤ rate i) :
    0 ≤ ownerCost rate row x := by
  unfold ownerCost
  cases owner row x with
  | none => exact le_rfl
  | some i => exact h i

variable [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]

/-- Sum each identified user's weight before returning the public coins. -/
def reward (rate : Fin u → ℝ) (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R) :
    Flow u C S R → Finset Bits → ℝ
  | .stop, _ => 0
  | @Flow.draw _ _ _ _ _X _ _ next, seen => mean fun v => reward rate row enc coins (next v) seen
  | .read x next, seen =>
      ownerCost rate row x + reward rate row enc coins (next (coins x)) (insert x seen)
  | .issue i next, seen => mean fun m : M => mean fun s : S => mean fun r : R =>
      reward rate row enc coins (next (enc i m r,s)) seen
  | .dec i ct next, seen => reward rate row enc coins (next (reply row enc coins seen i ct)) seen

def visits (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R)
    (a : Flow u C S R) (seen : Finset Bits) (i : Fin u) : ℝ :=
  reward (fun j => if j = i then 1 else 0) row enc coins a seen

private theorem mean_lower {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  (mean_const (X:=X) 0).symm.trans_le (mean_le _ _ h)

theorem reward_nn (rate : Fin u → ℝ) (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R)
    (a : Flow u C S R) (seen : Finset Bits) (h : ∀ i, 0 ≤ rate i) :
    0 ≤ reward rate row enc coins a seen := by
  induction a generalizing seen with
  | stop => exact le_of_eq (reward.eq_1 ..).symm
  | draw X next ih => rw [reward]; exact mean_lower fun v => ih v _
  | read x next ih => rw [reward]; exact add_nonneg (ownerCost_nn rate row x h) (ih _ _)
  | issue i next ih =>
    rw [reward]
    exact mean_lower fun m => mean_lower fun s => mean_lower fun r => ih _ _
  | dec i ct next ih => rw [reward]; exact ih _ _

private theorem mean_upper_visit {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} {a : ℝ}
    (h : ∀ x, f x ≤ a) : mean f ≤ a := (mean_le _ _ h).trans_eq (mean_const a)

theorem reward_le (rate : Fin u → ℝ) (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R)
    (a : Flow u C S R) (seen : Finset Bits) {δ : ℝ} (legal : Fits a n g d)
    (hδ : 0 ≤ δ) (hle : ∀ i, rate i ≤ δ) :
    reward rate row enc coins a seen ≤ (g:ℝ)*δ := by
  induction a generalizing n g d seen with
  | stop => rw [reward]; positivity
  | draw X next ih => rw [reward]; exact mean_upper_visit fun v => ih v _ (legal v)
  | read x next ih =>
    obtain ⟨pos,tail⟩ := legal
    have h : ownerCost rate row x ≤ δ := by
      unfold ownerCost
      cases owner row x with
      | none => exact hδ
      | some i => exact hle i
    rw [reward]
    apply (add_le_add h (ih _ _ (tail _))).trans_eq
    rw [Nat.cast_sub pos,Nat.cast_one]
    ring
  | issue i next ih =>
    rw [reward]
    exact mean_upper_visit fun m => mean_upper_visit fun s =>
      mean_upper_visit fun r => ih _ _ (legal.2 _)
  | dec i ct next ih => rw [reward]; exact ih _ _ (legal.2 _)

private theorem mean_dot {X : Type} [Fintype X] (f : X → Fin u → ℝ) (rate : Fin u → ℝ) :
    mean (fun x => ∑ i, f x i * rate i) = ∑ i, mean (fun x => f x i) * rate i := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.sum_mul, div_mul_eq_mul_div]

omit [Nonempty M] [Nonempty S] [Nonempty R] in
theorem reward_eq (rate : Fin u → ℝ) (row : Row u M S) (enc : Enc u M R C) (coins : Bits → R)
    (a : Flow u C S R) (seen : Finset Bits) :
    reward rate row enc coins a seen = ∑ i, visits row enc coins a seen i * rate i := by
  unfold visits
  induction a generalizing seen with
  | stop => simp [reward]
  | draw X next ih => simp only [reward, ih, mean_dot]
  | read x next ih =>
    simp only [reward, ih, add_mul, Finset.sum_add_distrib]
    congr 1
    unfold ownerCost
    cases owner row x <;> simp [Option.elim]
  | issue i next ih => simp only [reward, ih, mean_dot]
  | dec i ct next ih => simp only [reward, ih]

end
end Frodo.Security.Figure5Matching
