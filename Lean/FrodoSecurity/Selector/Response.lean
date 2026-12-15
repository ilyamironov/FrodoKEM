import Selector.Column
import Mathlib.Algebra.BigOperators.Fin

/-!
# Frodo response, decryption cancellation and the row bound

A key column is stored as x = (e, -s). The matching fresh row is
y = (s', e'). Residual noise in a cell is z + ∑ j, y j * x j, where
z is one entry of E''. All algebra works over a commutative ring,
in particular residues modulo a power of two. We use n + n for 2n.
-/
noncomputable section
namespace GHS25.Selector.Shift.Frodo

open Law

variable {R B : Type*} {n : ℕ}

abbrev Tape (R : Type*) (n : ℕ) := Fin (n + n) → R
abbrev Design (R : Type*) (n : ℕ) := Fin n → Fin n → R
abbrev Batch (R : Type*) (n : ℕ) := Fin 8 → Tape R n
abbrev Block (R : Type*) := Fin 8 → Fin 8 → R

def left (x : Tape R n) (j : Fin n) := x (Fin.castAdd n j)
def right (x : Tape R n) (j : Fin n) := x (Fin.natAdd n j)

variable [CommRing R]

/-- The n normal-form LWE samples for one public column. -/
def response (A : Design R n) (x : Tape R n) (i : Fin n) : R :=
  (∑ j, A i j * (-right x j)) + left x i

theorem response_add (A : Design R n) (x d : Tape R n) :
    response A (x + d) = response A x + response A d := by
  funext i
  simp only [response, left, right, Pi.add_apply, neg_add, mul_add, Finset.sum_add_distrib]
  ring

/-- A cell of S'B + E'' + Encode(m) − (S'A + E') S. -/
def decryptCell (A : Design R n) (x y : Tape R n) (z μ : R) : R :=
  (∑ i, left y i * response A x i) + z + μ -
    ∑ j, ((∑ i, left y i * A i j) + right y j) * (-right x j)

def noise (x y : Tape R n) (z : R) : R := z + ∑ j, y j * x j

/-- The public matrix cancels identically, including for reused rows. -/
theorem cancel (A : Design R n) (x y : Tape R n) (z μ : R) :
    decryptCell A x y z μ = μ + noise x y z := by
  have cross : ∑ i, left y i * (∑ j, A i j * (-right x j)) =
      ∑ j, (∑ i, left y i * A i j) * (-right x j) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  unfold decryptCell response noise
  rw [Fin.sum_univ_add (fun j => y j * x j)]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [cross]
  simp only [left, right, mul_neg, Finset.sum_neg_distrib]
  ring

variable [AddCommGroup B]

/-- A decoder translated by a codeword adds the corresponding symbol.
This is the only property of the scalar codec used below. -/
def Translates (enc : B → R) (dec : R → B) : Prop :=
  ∀ m z, dec (enc m + z) = dec z + m

/-- Simultaneous correctness of the whole message, for fixed tapes. -/
def recover (enc : B → R) (dec : R → B) (A : Design R n) (k : Batch R n)
    (m : Block B) (y : Batch R n) (z : Block R) : Block B :=
  fun i j => dec (decryptCell A (k j) (y i) (z i j) (enc (m i j)))

theorem fails_iff {enc : B → R} {dec : R → B} (hc : Translates enc dec)
    (A : Design R n) (k : Batch R n) (m : Block B) (y : Batch R n) (z : Block R) :
    recover enc dec A k m y z ≠ m ↔
      ∃ i j, dec (noise (k j) (y i) (z i j)) ≠ 0 := by
  unfold Translates at hc
  simp only [ne_eq, funext_iff, recover, cancel, hc, add_eq_right]
  simp only [not_forall]

/-- Pointwise indicator. -/
def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem union_bound (P : Fin 8 → Fin 8 → Prop) :
    ind (∃ i j, P i j) ≤ ∑ i, ∑ j, ind (P i j) := by
  classical
  have h (i j : Fin 8) : 0 ≤ ind (P i j) := by unfold ind; split <;> norm_num
  have g (i : Fin 8) : 0 ≤ ∑ j, ind (P i j) := Finset.sum_nonneg fun j _ => h i j
  by_cases he : ∃ i j, P i j
  · obtain ⟨i,j,hij⟩ := he
    have eq : ind (∃ a b, P a b) = ind (P i j) := by
      simp [ind, hij, show ∃ a b, P a b from ⟨i,j,hij⟩]
    rw [eq]
    exact (Finset.single_le_sum (fun t _ => h i t) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun t _ => g t) (Finset.mem_univ i))
  · rw [show ind (∃ i j, P i j) = 0 by simp [ind, he]]
    exact Finset.sum_nonneg fun i _ => g i

private theorem marginal {Ω : Type*} [Fintype Ω] (p : Law Ω) (i : Fin 8) (f : Ω → ℝ) :
    (p.iid (Fin 8)).avg (fun w => f (w i)) = p.avg f := by
  rw [← resample p i (fun w => f (w i))]
  simp only [Function.update_self, avg_const]

variable [Fintype R]

/-- Conditional failure of one fixed cell with independently sampled
fresh encryption coefficients. -/
def cellRate (χ : Law R) (dec : R → B) (x : Tape R n) : ℝ :=
  (χ.iid (Fin (n+n))).avg fun y => χ.avg fun z => ind (dec (noise x y z) ≠ 0)

/-- Real conditional failure before removing the public matrix and message. -/
def realRate (χ : Law R) (enc : B → R) (dec : R → B) (A : Design R n)
    (k : Batch R n) (m : Block B) : ℝ :=
  ((χ.iid (Fin (n+n))).iid (Fin 8)).avg fun y =>
    ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z => ind (recover enc dec A k m y z ≠ m)

/-- Only the key columns remain fixed. No independence across cells
of the decryption result is assumed. -/
def keyRate (χ : Law R) (dec : R → B) (k : Batch R n) : ℝ :=
  ((χ.iid (Fin (n+n))).iid (Fin 8)).avg fun y =>
    ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z =>
      ind (∃ i j, dec (noise (k j) (y i) (z i j)) ≠ 0)

theorem rate_eq (χ : Law R) {enc : B → R} {dec : R → B} (hc : Translates enc dec)
    (A : Design R n) (k : Batch R n) (m : Block B) :
    realRate χ enc dec A k m = keyRate χ dec k := by
  simp only [realRate, keyRate, fails_iff hc]

theorem row_union (χ : Law R) (dec : R → B) (k : Batch R n) :
    keyRate χ dec k ≤ 8 * ∑ j, cellRate χ dec (k j) := by
  calc
    _ ≤ ((χ.iid (Fin (n+n))).iid (Fin 8)).avg fun y =>
          ((χ.iid (Fin 8)).iid (Fin 8)).avg fun z =>
            ∑ i, ∑ j, ind (dec (noise (k j) (y i) (z i j)) ≠ 0) := by
      apply avg_mono
      intro y
      apply avg_mono
      intro z
      exact union_bound (fun i j => dec (noise (k j) (y i) (z i j)) ≠ 0)
    _ = _ := by
      simp only [avg_sum]
      have marginal_cell (i j : Fin 8) :
          ((χ.iid (Fin (n+n))).iid (Fin 8)).avg (fun y =>
            ((χ.iid (Fin 8)).iid (Fin 8)).avg (fun z =>
              ind (dec (noise (k j) (y i) (z i j)) ≠ 0))) =
          cellRate χ dec (k j) := by
        rw [marginal (χ.iid (Fin (n+n))) i
          (fun v => ((χ.iid (Fin 8)).iid (Fin 8)).avg
            fun z => ind (dec (noise (k j) v (z i j)) ≠ 0))]
        apply congrArg (avg (χ.iid (Fin (n+n))))
        funext v
        rw [marginal (χ.iid (Fin 8)) i (fun z => ind (dec (noise (k j) v (z j)) ≠ 0))]
        exact marginal χ j (fun a => ind (dec (noise (k j) v a) ≠ 0))
      simp only [marginal_cell, Fin.sum_const, nsmul_eq_mul, Nat.cast_ofNat]

end GHS25.Selector.Shift.Frodo
