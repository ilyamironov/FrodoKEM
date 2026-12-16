import FO.Model
import FO.Read
import FO.Rotation

/-!
# Replacing a decompressed decapsulation test

For a fixed raw decryption address, the acceptance predicate is a test on the
coins at a single cell. Its fraction is bounded by spreadness. The two answer
permutations preserve the ciphertext, hence commute with the address-controlled
reflection. Their difference costs at most a factor two in norm.
-/

noncomputable section
open scoped Classical
namespace FO

variable {M R C K W : Type} [DecidableEq M]
    [Fintype M] [Fintype R] [Nonempty R] [Fintype W]

private def pass (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (a : Probe C (Option K) W) (z : DB M R × W) : Prop :=
  accept E D m c0 z.1 (a.addr z.2)

omit [Fintype M] [Fintype R] [Nonempty R] [Fintype W] in
private lemma pass_label (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (a : Probe C (Option K) W) (d : DB M R) (w : W) (x : M)
    (ha : dAddr D m c0 a w = some x) (v : Option R) :
    pass E D m c0 a (Function.update d x v,w) ↔ ∃ r, v = some r ∧ E x r = a.addr w := by
  unfold dAddr at ha
  simp [pass, accept, ha, hit]

private lemma pass_comm (E : M → R → C) (D : C → Option M) (m : M)
    (c0 : C) (a : Probe C (Option K) W) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x c, frac (fun r => E x r = c) ≤ p) (u : St M R W) :
    mag (cut (pass E D m c0 a) (rot (dAddr D m c0 a) u) -
       rot (dAddr D m c0 a) (cut (pass E D m c0 a) u)) ≤ Real.sqrt (2 * p) * mag u := by
  apply mag_bound
  refine rot_comm _ _ hp0 ?_ _
  intro d w x ha
  right
  constructor
  · rw [pass_label E D m c0 a d w x ha]
    simp
  · have h : (fun r : R => pass E D m c0 a (Function.update d x (some r),w)) =
        (fun r => E x r = a.addr w) := by
      funext r
      apply propext
      rw [pass_label E D m c0 a d w x ha]
      simp
    rw [h]
    exact hp _ _

omit [Fintype M] [Nonempty R] [Fintype W] in
private lemma plain_rot (D : C → Option M) (m : M) (c0 : C)
    (a : Probe C (Option K) W) (f : C → Option K) (u : St M R W) :
    rot (dAddr D m c0 a) (readDB a (fun _ => f) u) =
      readDB a (fun _ => f) (rot (dAddr D m c0 a) u) := by
  funext ⟨d,w⟩
  simp only [rot, dAddr, readDB, a.fixed]

omit [DecidableEq M] [Fintype M] [Fintype R] [Nonempty R] [Fintype W] in
private lemma answer_split (E : M → R → C) (D : C → Option M) (m : M)
    (c0 : C) (H : M → K) (a : Probe C (Option K) W) (u : St M R W) :
    readDB a (secret E D m c0 H) u =
      readDB a (fun _ c => (D c).map H) (cut (pass E D m c0 a) u) -
      readDB a (fun _ _ => none) (cut (pass E D m c0 a) u - u) := by
  funext ⟨d,w⟩
  by_cases h : accept E D m c0 d (a.addr w) <;>
    simp [Pi.sub_apply, secret, readDB, cut, pass, a.fixed, h]

private lemma two_actions {I : Type} [Fintype I] (A B : Vec I → Vec I)
    (hA : Iso A) (hB : Iso B) (v w u : Vec I) :
    mag ((A v - B (v - u)) - (A w - B (w - u))) ≤ 2 * mag (v - w) := by
  have hw : (A v - B (v - u)) - (A w - B (w - u)) =
      (A v - A w) - (B (v - u) - B (w - u)) := by
    funext i
    simp only [Pi.sub_apply]
    ring
  rw [hw]
  refine (mag_triangle _ 0 _).trans ?_
  rw [sub_zero, mag_sub_comm 0, sub_zero, hA.dist, hB.dist, sub_sub_sub_cancel_right, two_mul]

lemma dOp_bound_scaled (E : M → R → C) (D : C → Option M) (m : M)
    (c0 : C) (H : M → K) (a : Probe C (Option K) W) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x c, frac (fun r => E x r = c) ≤ p) (u : St M R W) :
    mag (dOp E D m c0 H a u - readDB a (secret E D m c0 H) u) ≤ 2 * Real.sqrt (2*p) * mag u := by
  have hr := rot_iso (R := R) (dAddr D m c0 a)
  let Q := cut (pass E D m c0 a)
  let F := rot (R := R) (dAddr D m c0 a)
  have hb : mag (F (Q (F u)) - Q u) ≤ Real.sqrt (2 * p) * mag u := by
    have h := pass_comm E D m c0 a hp0 hp u
    have ht := hr.dist (Q (F u)) (F (Q u))
    unfold F at *
    rw [rot_twice] at ht
    exact ht.le.trans h
  simp only [dOp, answer_split E D m c0 H a, hr.1, plain_rot D m c0 a, rot_twice]
  rw [mul_assoc]
  exact (two_actions _ _ (readDB_iso _ _) (readDB_iso _ _) _ _ _).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))

lemma dOp_bound (E : M → R → C) (D : C → Option M) (m : M)
    (c0 : C) (H : M → K) (a : Probe C (Option K) W) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x c, frac (fun r => E x r = c) ≤ p) (u : St M R W) (hu : mass u = 1) :
    mag (dOp E D m c0 H a u - readDB a (secret E D m c0 H) u) ≤ 2 * Real.sqrt (2*p) := by
  have h := dOp_bound_scaled E D m c0 H a hp0 hp u
  simpa only [show mag u = 1 by rw [mag, hu, Real.sqrt_one], mul_one] using h

end FO
