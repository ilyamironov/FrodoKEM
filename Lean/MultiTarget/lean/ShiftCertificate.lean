import ShiftMoment
import ShiftRare
import ShiftTail
import ShiftDP
import ShiftLift
import ShiftProfiles

/-! Combine the modular cell bound with the finite convolution certificate.
The only numerical hypotheses below concern deterministic, adversary-independent
tables and one-dimensional sums. No conditional failure bound is assumed. -/
open Frodo.Algebraic Frodo.Security.Figure5Matching
open Frodo.KEM (Profile)
namespace GHS25.Selector.OneShift
open Shift Shift.Frodo
open scoped Classical
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable (p : Profile)

/-- The extra noise entry has coefficient one. -/
def scale : ℝ := (tilt p) ^ (-threshold p.d p.b) * mgf (wordLaw p) (liftWord p) (tilt p) 1

theorem scale_pos : 0 < scale p :=
  mul_pos (zpow_pos (zero_lt_one.trans (tilt_gt p)) _) (mgf_pos _ _ (zero_lt_one.trans (tilt_gt p)) _)

def profile : Parameters (Residue p.d) where
  ν := shiftLaw p
  positive := shiftLaw_zero_pos p
  α := order p
  order := by exact_mod_cast order_gt p
  c := C p * scale p
  c_nn := (mul_pos (C_pos p) (scale_pos p)).le
  w := weight (wordLaw p) (liftWord p) (tilt p)
  w_nn x := (mgf_pos _ _ (zero_lt_one.trans (tilt_gt p)) _).le

/-- A baseline with the same shift and no DP. -/
def markov : Parameters (Residue p.d) :=
  { profile p with c := (1 + 1/tilt p) * scale p
                   c_nn := mul_nonneg (by have := tilt_gt p; positivity) (scale_pos p).le }

def entry := cellRate (n:=p.n) (wordLaw p) (decode p.d p.b)

theorem markov_excess (u : ℝ) : (markov p).excess (wordLaw p) u (entry p) = 0 := by
  have point (x : Fin (p.n+p.n) → Residue p.d) :
      entry p x ≤ (markov p).c * ∏ i, (markov p).w (x i) := by
    have h := cellRate_le_chernoff (b_lt_d p) (wordLaw p) (liftWord p)
      (lift_cast p) (wordLaw_symm p) (lift_odd p) (tilt_gt p) x
    rw [mul_assoc (1 + _) _ _, mul_comm (mgf _ _ _ _)] at h
    exact h
  unfold Parameters.excess
  simp only [max_eq_right (sub_nonpos.mpr (point _)), Law.avg_const, mul_zero]

abbrev Rows := DP.Certificate (Residue p.d) (radiusWord p)

def Checked (rows : Rows p) : Prop :=
  DP.Valid (wordLaw p) (liftWord p) (tilt p) (radiusWord p) (threshold p.d p.b)
    (params p).k1 (params p).k2 (params p).k3 (C p) rows

def rareBound (u : ℝ) : ℝ :=
  let m := p.n+p.n
  let w := (profile p).w
  let hit := tiltedHit (wordLaw p) (liftWord p) w
  64*u*(2*scale p*((wordLaw p).avg w)^m *
    (binomialLT m (params p).k1 (hit 1) + binomialLT m (params p).k2 (hit 2) +
      binomialLT m (params p).k3 (hit 3)))

theorem excess_bound (rows : Rows p) (cert : Checked p rows) {u : ℝ} (hu : 0 ≤ u) :
    (profile p).excess (wordLaw p) u (entry p) ≤ rareBound p u := by
  have hw (a) : 0 < (profile p).w a :=
    mgf_pos (wordLaw p) (liftWord p) (zero_lt_one.trans (tilt_gt p)) (liftWord p a)
  have cost (x : Fin (p.n+p.n) → Residue p.d) (k : ℝ)
      (h : run (wordLaw p) (liftWord p) (tilt p) (1 :: mags (liftWord p) x)
        (overshoot (tilt p)) (threshold p.d p.b) ≤ k) :
      entry p x ≤ k * scale p * ∏ i, (profile p).w (x i) := by
    refine (cellRate_le_tilted (b_lt_d p) (wordLaw p) (liftWord p)
      (lift_cast p) (wordLaw_symm p) (lift_odd p) (tilt_gt p) x).trans ?_
    rw [mul_assoc k, mul_comm k]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (scale_pos p).le
      (Finset.prod_nonneg fun i _ => (hw (x i)).le))
  unfold Parameters.excess
  refine mul_le_mul_of_nonneg_left (exceptional_column_bound (wordLaw p) (liftWord p)
    (profile p).w hw (params p).k1 (params p).k2 (params p).k3
    (profile p).c_nn (scale_pos p).le (entry p) ?_ ?_) (by positivity)
  · intro x support counts
    apply cost x (C p)
    refine run_le_of_certificate (tilt_gt p) cert _ ?_ counts.1 counts.2.1 counts.2.2
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact lift_bound p (x i) (support i)
  · intro x _
    exact cost x 2 (run_overshoot_le_two _ _ (tilt_gt p).le _ _)

/-- Explicit finite inputs for the sharp numerical corollaries. `rows` is
independent of both user selection and the distinguishing experiment. -/
structure Inputs (rows : Rows p) : Prop where
  checked : Checked p rows
  rare : rareBound p (2^32) ≤ etaCeil p
  moment : (profile p).coeff (wordLaw p) (2^32) (p.n+p.n) ≤ dCeil p

theorem table_bound {rows : Rows p} (num : Inputs p rows) {L ε : ℝ}
    (hl : L ≤ transferCeil p) (hn : 0 ≤ ε) (hard : ε ≤ 1/2^33) :
    (profile p).price (wordLaw p) (2^32) (entry p) ε + L ≤ (2:ℝ)^(-targetBits p) := by
  rw [Parameters.price, add_comm _ L, ← add_assoc]
  exact scalar_bound p hn hard ((excess_bound p rows num.checked (by positivity)).trans num.rare)
    num.moment hl

end
end GHS25.Selector.OneShift
