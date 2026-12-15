import Selector.Sampler

/-!
# Reference profiles for the GHS25 selector

These choices match the integer calculation in Correctness/selector.py.
The parameters fix the exact finite expression whose decimal upper bounds
are checked separately. No numerical upper bound is assumed below.
-/

open Frodo.Security Frodo.Algebraic Frodo.Security.Spreadness
open Finset
noncomputable section
namespace GHS25.Selector.Shift.Frodo.Reference

structure Params where
  tilt : ℕ
  order : ℕ
  window : ℕ
  shift₁ : ℕ
  shift₂ : ℕ
  cutoff : ℕ

/-- Tilt in millionths, moment order, taper width, per-pair weights in
millionths before dyadic rounding, and first frequency omitted. -/
def params : Level → Params
  | .l640  => ⟨1045811, 433,  213, 217564, 231223, 13⟩
  | .l976  => ⟨1066371, 633,  439, 440048,  71761, 19⟩
  | .l1344 => ⟨1177980,  64, 2850, 259430,      0, 48⟩

def tilt (l : Level) : ℝ := ((params l).tilt : ℝ) / 1000000

theorem tilt_gt (l : Level) : 1 < tilt l := by
  cases l <;> norm_num [tilt, params]

def index (j : Fin 2048) : ℕ := min j.val (2048 - j.val)

def active (l : Level) : Finset (Fin 2048) :=
  univ.filter fun j => index j < (params l).cutoff

/-- Numerator of the mass assigned to each sign of a nonzero shift,
with denominator 2^24. Truncated subtraction implements the taper. -/
def numerator (w a k : ℕ) : ℕ :=
  (a * 2^24 * (w - k*k)) / (2000000 * w)

theorem at_zero (w a k : ℕ) : numerator w a k ≤ numerator w a 0 := by
  unfold numerator
  rw [zero_mul, Nat.sub_zero]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le ..))

def dyadic (w a k : ℕ) : ℝ := (numerator w a k : ℝ) / (2^24)

theorem center_pos (l : Level) (k : ℕ) :
    0 < 1 - 2 * dyadic (params l).window (params l).shift₁ k -
            2 * dyadic (params l).window (params l).shift₂ k := by
  let w := (params l).window
  let a := (params l).shift₁
  let b := (params l).shift₂
  have h : 2 * numerator w a 0 + 2 * numerator w b 0 < 2^24 := by
    dsimp only [w,a,b]
    cases l <;> decide
  have ht : 2 * numerator w a k + 2 * numerator w b k < 2^24 := by
    have ha := at_zero w a k
    have hb := at_zero w b k
    omega
  have hh : 2 * (numerator w a k : ℝ) + 2 * (numerator w b k : ℝ) < 2^24 :=
    by exact_mod_cast ht
  change 0 < 1 - 2 * dyadic w a k - 2 * dyadic w b k
  unfold dyadic
  linarith only [hh]

section Shifts
variable {X : Type*} [Fintype X] [AddCommGroup X] [DecidableEq X]

private def atom (w : ℝ) (a x : X) : ℝ := if x = a then w else 0

omit [Fintype X] [AddCommGroup X] in
private theorem atom_nn {w : ℝ} (hw : 0 ≤ w) (a x : X) : 0 ≤ atom w a x := by
  unfold atom
  split <;> simp [hw]

omit [AddCommGroup X] in
private theorem sum_atom (w : ℝ) (a : X) : ∑ x, atom w a x = w := by
  simp [atom]

/-- Two equally weighted signs at each nonzero magnitude. -/
private def mix (x y : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < 1 - 2*a - 2*b) : Law X where
  mass t := atom (1 - 2*a - 2*b) 0 t + (atom a x t + atom a (-x) t) +
    (atom b y t + atom b (-y) t)
  nonneg t := add_nonneg (add_nonneg (atom_nn hz.le _ _)
    (add_nonneg (atom_nn ha _ _) (atom_nn ha _ _)))
    (add_nonneg (atom_nn hb _ _) (atom_nn hb _ _))
  total := by
    simp only [sum_add_distrib, sum_atom]
    ring

private theorem mix_zero (x y : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < 1 - 2*a - 2*b) : 0 < (mix x y a b ha hb hz).mass 0 := by
  have hh : 0 < atom (1 - 2*a - 2*b) (0 : X) 0 := by simpa [atom] using hz
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hh
    (add_nonneg (atom_nn ha _ _) (atom_nn ha _ _)))
    (add_nonneg (atom_nn hb _ _) (atom_nn hb _ _))

end Shifts

theorem dyadic_nn (w a k : ℕ) : 0 ≤ dyadic w a k := by unfold dyadic; positivity

def shifts (l : Level) (j : Fin 2048) : Law (Residue (width l)) :=
  mix 1 2 _ _ (dyadic_nn _ _ _) (dyadic_nn _ _ _) (center_pos l (index j))

theorem shifts_positive (l : Level) (j : Fin 2048) : 0 < (shifts l j).mass 0 :=
  mix_zero 1 2 _ _ (dyadic_nn _ _ _) (dyadic_nn _ _ _) (center_pos l (index j))

/-- Instance of the exact selection bound for any positive user count. -/
def certificate (l : Level) {u : ℝ} (hu : 0 < u) :
    Certificate (Sampler.law l) u (FailureLaw.messageBits l) 2048 :=
  Sampler.exactCertificate l (active l) (shifts l) hu (by decide) (tilt_gt l)
    (show 1 ≤ (params l).order by cases l <;> decide) (fun j _ => shifts_positive l j)

def delta (l : Level) : ℝ :=
  ((certificate l (show (0 : ℝ) < 2^32 by positivity)).estimate (dimension l)).delta

private theorem delta_of_card (l : Level) {u : ℝ} (hu : 0 < u) (h : u = 2^32) :
    ((certificate l hu).estimate (dimension l)).delta = delta l := by
  subst u
  rfl

/-- For the reference user count and all three profiles the only
security hypotheses are the gaps of the ordinary and shifted tests.
The right hand side retains its exact finite expression. -/
theorem selected {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (l : Level)
    (hc : Fintype.card I = 2^32) (Q : Rule I (width l) (dimension l)) {e : ℝ}
    (plain : columnGap (Sampler.law l) (Q.experiment (Sampler.law l)).test ≤ e)
    (shifted : ∀ j ∈ active l, columnGap (Sampler.law l)
      ((Q.experiment (Sampler.law l)).shiftedTest
        ((shifts l j).iid (Fin (dimension l + dimension l)))) ≤ e) :
    (Q.experiment (Sampler.law l)).risk (p (Sampler.law l) (FailureLaw.messageBits l)) ≤
      (1 + 2^33 * e) * delta l := by
  have hu : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card I : ℝ) = 2^32 := by exact_mod_cast hc
  have result := selected_rate_lwe Q (certificate l hu) plain shifted
  rw [delta_of_card l hu h, h, show (2 : ℝ) * 2^32 = 2^33 by norm_num] at result
  exact result

end GHS25.Selector.Shift.Frodo.Reference
end
