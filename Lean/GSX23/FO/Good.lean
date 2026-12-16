import FO.Model
import FO.Rotation
import FO.Read

/-!
# The good database sector

A database in the good sector has a blank challenge slot and every recorded
pair decrypts correctly. The secret check and public search agree there.
The challenge slot is included in the projector, avoiding a separate
reachability condition in the comparison of interleaved operations.
-/

noncomputable section
open scoped Classical
namespace FO
variable {M R C K W : Type}

lemma secret_eq_public (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (H : M → K) (d : DB M R) (c : C) (hm : d m = none) (hb : ¬bad E D d) :
    secret E D m c0 H d c = publicAns E c0 H d c := by
  by_cases hc : c = c0
  · simp [secret, publicAns, accept, cand, hc]
  by_cases hf : ∃ x, hit E c d x
  · let x := firstHit E c d hf
    have hx : hit E c d x := firstHit_spec E c d hf
    obtain ⟨r,hr,her⟩ := hx
    have hdec : D c = some x := by
      rw [← her]
      exact by_contra fun h => hb ⟨x,r,hr,h⟩
    have hne : x ≠ m := by
      intro he
      rw [he, hm] at hr
      contradiction
    have ha : accept E D m c0 d c :=
      ⟨x, by simp [cand, hc, hdec, hne], r, hr, her⟩
    unfold secret publicAns lookup
    rw [ite_eq_left ha, ite_eq_right hc, dite_eq_left hf, hdec]
  · have ha : ¬accept E D m c0 d c := by
      rintro ⟨x, _, hx⟩
      exact hf ⟨x, hx⟩
    unfold secret publicAns lookup
    rw [ite_eq_right ha, ite_eq_right hc, dite_eq_right hf]
    rfl

variable [DecidableEq M]

private lemma dirty_update (E : M → R → C) (D : C → Option M) (m x : M)
    (d : DB M R) (w : W) (r : Option R) (hxm : x ≠ m) :
    dirty E D m (Function.update d x r,w) ↔
    dirty E D m (Function.update d x none,w) ∨
      ∃ t, r = some t ∧ D (E x t) ≠ some x := by
  simp only [dirty, bad, Function.update_of_ne hxm.symm]
  constructor
  · rintro (hm | ⟨y, t, hy, hfail⟩)
    · exact Or.inl (Or.inl hm)
    · by_cases he : y = x
      · subst y
        exact Or.inr ⟨t, by simpa only [Function.update_self] using hy, hfail⟩
      · exact Or.inl (Or.inr ⟨y, t, by simpa only [Function.update_of_ne he] using hy, hfail⟩)
  · rintro ((hm | ⟨y, t, hy, hfail⟩) | ⟨t, hr, hfail⟩)
    · exact Or.inl hm
    · by_cases he : y = x
      · subst y
        have hc : (none : Option R) = some t := by simpa only [Function.update_self] using hy
        contradiction
      · exact Or.inr ⟨y, t, by simpa only [Function.update_of_ne he] using hy, hfail⟩
    · exact Or.inr ⟨x, t, by simpa only [Function.update_self] using hr, hfail⟩

variable [Fintype M] [Fintype R] [Nonempty R] [Fintype W]

private lemma gRot_bound (E : M → R → C) (D : C → Option M) (m : M)
    (a : Probe M R W) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ) (u : St M R W) :
    mag (cut (dirty E D m) (rot (gAddr (fun x => x = m) a) u) -
      rot (gAddr (fun x => x = m) a) (cut (dirty E D m) u)) ≤
    Real.sqrt (2*δ) * mag u := by
  apply mag_bound
  apply rot_comm _ _ h0
  intro d w x ha
  have hx : x ≠ m := by
    unfold gAddr at ha
    split at ha
    · contradiction
    · rename_i hne
      exact (Option.some.inj ha) ▸ hne
  by_cases hb : dirty E D m (Function.update d x none,w)
  · exact Or.inl (fun r => (dirty_update E D m x d w r hx).mpr (Or.inl hb))
  · refine Or.inr ⟨hb, ?_⟩
    have hp : (fun r : R => dirty E D m (Function.update d x (some r),w)) =
        (fun r => D (E x r) ≠ some x) := by
      funext r
      apply propext
      rw [dirty_update E D m x d w (some r) hx]
      simp [hb]
    rw [hp]
    exact h x

lemma gOp_bound (E : M → R → C) (D : C → Option M) (m : M) (g : M → R)
    (a : Probe M R W) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ) (u : St M R W) :
    mag (cut (dirty E D m) (gOp (fun x => x = m) g a u) -
      gOp (fun x => x = m) g a (cut (dirty E D m) u)) ≤
    (2*Real.sqrt (2*δ)) * mag u := by
  let test := fun x => x = m
  let F := rot (R:=R) (gAddr test a)
  let O := readDB a.withBlank (fun d : DB M R => fun x => @ite (Option R) (test x) (Classical.propDecidable _) (some (g x)) (d x))
  let P := cut (dirty E D m (W:=W))
  have hF : Iso F := rot_iso _
  have hO : Iso O := readDB_iso _ _
  have hcomm (z : St M R W) : P (O z) = O (P z) := rfl
  have hstep (z : St M R W) : mag (P (F z) - F (P z)) ≤ Real.sqrt (2*δ) * mag z :=
    gRot_bound E D m a h0 h z
  change mag (P (F (O (F u))) - F (O (F (P u)))) ≤ _
  apply (mag_triangle _ (F (P (O (F u)))) _).trans
  have houter := hstep (O (F u))
  rw [hO.mag_eq, hF.mag_eq] at houter
  rw [hF.dist, hcomm, hO.dist, two_mul, add_mul]
  exact add_le_add houter (hstep u)

end FO
