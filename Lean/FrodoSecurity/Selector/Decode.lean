import Selector.Envelope
import Selector.Response
import SecurityProofs.Correctness.Decoding
import SecurityProofs.PKE.Theorem3

/-!
# Frodo's modular column and scalar decoder

The dot product agrees with the actual PKE column routine. We use the
repository's decoding theorems, including the tie rule at the lower
boundary of the correct interval. Here D and B are the modulus and
symbol widths, respectively.
-/

open Frodo.Security Frodo.Security.Decoding Frodo.Algebraic

noncomputable section
namespace GHS25.Selector.Shift.Frodo

variable {D B n : ℕ}

scoped instance residueRing (D : ℕ) : CommRing (Residue D) := Fin.instCommRing _

private theorem dot_sum (x y : PKE.Vec D n) :
    PKE.dot x y = ∑ i, x i * y i := by
  unfold PKE.dot
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

theorem response_colFrom (A : Mat D n n) (x : Tape (Residue D) n) :
    response A x = PKE.colFrom A (fun j => -right x j) (left x) := by
  funext i
  rw [PKE.colFrom, dot_sum]
  rfl

def encode (D B : ℕ) (m : ZMod (2^B)) : Residue D := ec D B m.val

def decode (D B : ℕ) (x : Residue D) : ZMod (2^B) := dc D B x.val

theorem decode_cast (hBD : B ≤ D) (z : ℤ) : decode D B (z : Residue D) = dc D B z := by
  have pos : 0 < ((2^D : ℕ) : ℤ) := by positivity
  unfold decode
  rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  have ht := dc_periodic hBD (z % ((2^D : ℕ) : ℤ)) (z / ((2^D : ℕ) : ℤ))
  have hz := Int.emod_add_mul_ediv z ((2^D : ℕ) : ℤ)
  push_cast at ht hz ⊢
  rw [mul_comm _ ((2 : ℤ)^D), hz] at ht
  exact ht.symm

theorem codec (hBD : B ≤ D) : Translates (encode D B) (decode D B) := by
  intro m z
  have hz : ((z.val : ℤ) : Residue D) = z := by simp
  rw [encode, ← hz, ← Int.cast_add, decode_cast hBD, dc_translate, decode_cast hBD]
  simp

theorem frodo_rate (hBD : B ≤ D) (χ : Law (Residue D)) (A : Mat D n n)
    (k : Batch (Residue D) n) (m : Block (ZMod (2^B))) :
    realRate χ (encode D B) (decode D B) A k m = keyRate χ (decode D B) k :=
  rate_eq χ (codec hBD) A k m

def threshold (D B : ℕ) : ℤ := 2 ^ (D - B - 1)

theorem threshold_eq (hBD : B < D) :
    (threshold D B : ℝ) = (stride D B : ℝ) / 2 := by
  unfold threshold stride
  push_cast
  have he : D - B = D - B - 1 + 1 := by omega
  conv_rhs => rw [he, pow_succ]
  ring

theorem tail_implication (hBD : B < D) (z : ℤ) (h : dc D B z ≠ 0) :
    threshold D B ≤ z ∨ threshold D B + 1 ≤ -z := by
  by_contra hn
  have low : -(threshold D B) ≤ z := by omega
  have high : z < threshold D B := by omega
  have hl : -(stride D B : ℝ) / 2 ≤ z := by
    rw [neg_div, ← threshold_eq hBD]
    exact_mod_cast low
  have hh : (z : ℝ) < (stride D B : ℝ) / 2 := by
    rw [← threshold_eq hBD]
    exact_mod_cast high
  apply h
  simpa [ec] using lemma1 hBD.le 0 z hl hh

open GHS25.Selector.Envelope

theorem cast_noise (v : Residue D → ℤ) (hv : ∀ a, (v a : Residue D) = a)
    (x y : Tape (Residue D) n) (a : Residue D) :
    (Envelope.residual v x (y,a) : Residue D) = noise x y a := by
  simp only [Envelope.residual, noise, Int.cast_add, Int.cast_sum, Int.cast_mul, hv]

private theorem tail_term (hBD : B < D) (z : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    w * ind (dc D B z ≠ 0) ≤
      (if threshold D B ≤ z then w else 0) +
      (if threshold D B + 1 ≤ -z then w else 0) := by
  classical
  by_cases h : dc D B z ≠ 0
  · rw [show ind (dc D B z ≠ 0) = 1 by simp [ind, h], mul_one]
    rcases tail_implication hBD z h with ha | hb
    · rw [ite_eq_left ha]
      exact le_add_of_nonneg_right (by split <;> simp [hw])
    · rw [ite_eq_left hb]
      exact le_add_of_nonneg_left (by split <;> simp [hw])
  · rw [show ind (dc D B z ≠ 0) = 0 by simp [ind, h], mul_zero]
    exact add_nonneg (by split <;> simp [hw]) (by split <;> simp [hw])

/-- The half-open decoding interval gives cutoffs T and T+1. Wrapping
around the modulus can only decrease the bound from the two tails. -/
theorem cellRate_le (hBD : B < D) (χ : Law (Residue D)) (v : Residue D → ℤ)
    (hv : ∀ a, (v a : Residue D) = a) (x : Tape (Residue D) n) :
    cellRate χ (decode D B) x ≤ tail (mass χ.mass) (Envelope.residual v x) (threshold D B) +
      tail (mass χ.mass) (fun y => -Envelope.residual v x y) (threshold D B + 1) := by
  unfold tail
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp only [cellRate, Law.avg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro a _
  rw [← cast_noise v hv, decode_cast hBD.le, ← mul_assoc]
  exact tail_term hBD _ _ (mul_nonneg ((χ.iid _).nonneg _) (χ.nonneg _))

/-- The tape coordinates are e followed by −s, whereas the conventional
LWE experiment draws s and e separately. -/
def signedPair (D n : ℕ) :
    (PKE.Vec D n × PKE.Vec D n) ≃ Tape (Residue D) n where
  toFun p := Fin.addCases p.2 (fun j => -p.1 j)
  invFun t := (fun j => -right t j, left t)
  left_inv p := by
    apply Prod.ext <;> funext j <;> simp only [left, right, Fin.addCases_left, Fin.addCases_right]
    exact neg_neg _
  right_inv t := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [left]
    · intro i
      simp only [right, Fin.addCases_right]
      exact neg_neg _

theorem signed_response (A : Design (Residue D) n) (s e : PKE.Vec D n) :
    response A (signedPair D n (s,e)) = PKE.colFrom A s e := by
  rw [response_colFrom (D := D) (n := n) A]
  have hs : (fun j => -right (signedPair D n (s,e)) j) = s := by
    funext j
    simp only [signedPair, Equiv.coe_fn_mk, right, Fin.addCases_right]
    exact neg_neg _
  have he : left (signedPair D n (s,e)) = e := by
    funext j
    simp [signedPair, left]
  rw [hs, he]

theorem signed_sample (χ : Law (Residue D)) (hs : ∀ x, χ.mass (-x) = χ.mass x)
    (f : Tape (Residue D) n → ℝ) :
    (χ.iid (Fin (n+n))).avg f =
      (χ.iid (Fin n)).avg fun s => (χ.iid (Fin n)).avg fun e =>
        f (signedPair D n (s,e)) := by
  unfold Law.avg
  rw [← Equiv.sum_comp (signedPair D n)
      (fun t => (χ.iid (Fin (n+n))).mass t * f t), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change (∏ j, χ.mass (signedPair D n (s,e) j)) * f (signedPair D n (s,e)) =
    (∏ j, χ.mass (s j)) * ((∏ j, χ.mass (e j)) * f (signedPair D n (s,e)))
  rw [Fin.prod_univ_add]
  simp only [signedPair, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right, hs]
  ring

/-- Conventional single-column decision experiment. Both selector tests
receive a normal-form challenge with an independent secret and error. -/
def columnGap (χ : Law (Residue D))
    (T : Design (Residue D) n → PKE.Vec D n → ℝ) : ℝ :=
  |(Law.uniform (Design (Residue D) n)).avg (fun A =>
    (χ.iid (Fin n)).avg fun s => (χ.iid (Fin n)).avg fun e => T A (PKE.colFrom A s e)) -
    (Law.uniform (Design (Residue D) n)).avg (fun A => (Law.uniform (PKE.Vec D n)).avg (T A))|

theorem gap_eq_columnGap {I : Type} [Fintype I]
    (E : Experiment I (Fin 8) (Design (Residue D) n) (Tape (Residue D) n) (PKE.Vec D n))
    (χ : Law (Residue D)) (hs : ∀ x, χ.mass (-x) = χ.mass x)
    (hχ : E.χ = χ.iid (Fin (n+n))) (hφ : E.φ = response)
    (T : Design (Residue D) n → PKE.Vec D n → ℝ) :
    E.gap T = columnGap χ T := by
  unfold Experiment.gap columnGap
  rw [hχ, hφ, Law.avg_comm]
  simp_rw [signed_sample χ hs, signed_response]

end GHS25.Selector.Shift.Frodo
