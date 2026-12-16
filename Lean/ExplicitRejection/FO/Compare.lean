import FO.Circuit
import FO.Good
import FO.Dec
import FO.Hybrid
import FO.Average

/-!
# Fixed-input comparison

Keep all classical randomness fixed during each norm argument. First replace
the secret test on the decompressed cell by a compressed one. Next compare
secret and public controls *without* changing the challenge predicate. Only
then replace the ideal predicate by the public ciphertext comparison.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R C K W : Type}
  [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

lemma gOp_iso (test : M → Prop) (g : M → R) (a : Probe M R W) :
    Iso (gOp test g a) :=
  (rot_iso (gAddr test a)).comp ((readDB_iso a.withBlank
    (fun d : DB M R => fun x => if test x then some (g x) else d x)).comp
      (rot_iso (gAddr test a)))

lemma sim_iso (test : M → Prop) (g : M → R) (H : M → K) (ans : DB M R → C → Option K)
    (t : Gate M R C K W) : Iso (simGate test g H ans t) := by
  cases t with
  | localOp A h => exact row_iso h
  | coins a => exact gOp_iso _ _ _
  | hash a => exact row_iso (readW_iso _ _)
  | decap a => exact readDB_iso _ _

lemma exact_iso (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (g : M → R) (H : M → K) (t : Gate M R C K W) : Iso (exactGate E D m c0 g H t) := by
  cases t with
  | localOp A h => exact row_iso h
  | coins a => exact gOp_iso _ _ _
  | hash a => exact row_iso (readW_iso _ _)
  | decap a =>
    exact (rot_iso (dAddr D m c0 a)).comp ((readDB_iso a (secret E D m c0 H)).comp
      (rot_iso (dAddr D m c0 a)))

omit [DecidableEq M] [Fintype R] [Fintype W] in
lemma clean_start (E : M → R → C) (D : C → Option M) (m : M) (v : Vec W) :
    cut (dirty E D m) (blank v) = 0 := by
  funext ⟨d,w⟩
  by_cases hd : d = (fun _ => none)
  · subst d; simp [cut, dirty, bad]
  · simp [cut, blank, hd]

def transition (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (g : M → R) (H : M → K) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ) (t : Gate M R C K W) :
    Step (dirty (W:=W) E D m) (2 * Real.sqrt (2*δ)) where
  L := simGate (· = m) g H (secret E D m c0 H) t
  R := simGate (· = m) g H (publicAns E c0 H) t
  left := sim_iso _ _ _ _ _
  right := sim_iso _ _ _ _ _
  query := t.isG
  ask := by
    cases t <;> simp only [Gate.isG, Bool.false_eq_true, false_implies]
    case coins a => exact fun _ => ⟨rfl, gOp_bound E D m g a h0 h⟩
  idle := by
    let p : DB M R → Prop := fun d => d m ≠ none ∨ bad E D d
    intro ht
    cases t with
    | localOp A hA => exact ⟨row_cut p hA, row_cut p hA, fun _ => rfl⟩
    | hash a => exact ⟨row_cut p (readW_iso a H), row_cut p (readW_iso a H), fun _ => rfl⟩
    | coins a => contradiction
    | decap a =>
      refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
      intro u
      funext ⟨d,w⟩
      by_cases hd : dirty E D m (d,w)
      · simp only [cut, hd, not_true_eq_false, ite_false]
      · have hc : d m = none ∧ ¬bad E D d := by simpa [dirty] using hd
        simp only [cut, simGate, readDB, secret_eq_public E D m c0 H d _ hc.1 hc.2]

private lemma compare_checks (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (g : M → R) (H : M → K) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ)
    (s : Program M R C K W) (v : Vec W) (hv : mass v = 1) (win : DB M R × W → Prop) :
    |mass (cut win (execute s (simGate (· = m) g H (secret E D m c0 H)) (blank v))) -
     mass (cut win (execute s (simGate (· = m) g H (publicAns E c0 H)) (blank v)))| ≤
       (2*(s.countP Gate.isG : ℝ)^2 - s.countP Gate.isG) * (2 * Real.sqrt (2*δ))^2 := by
  have hstep := sector_bound (s.map (transition E D m c0 g H h0 h))
    (blank v) win ((blank_mass v).trans hv) (clean_start E D m v) (by positivity)
  rw [List.foldl_map, List.foldl_map, List.countP_map] at hstep
  exact hstep

private lemma event_range {I : Type} [Fintype I] (u : Vec I) (win : I → Prop)
    (hu : mass u = 1) : 0 ≤ mass (cut win u) ∧ mass (cut win u) ≤ 1 := by
  refine ⟨mass_nonneg _, ?_⟩
  rw [← hu, ← mag_sq, ← mag_sq u]
  exact pow_le_pow_left₀ (mag_nonneg _) (mag_cut_le _ _) _

omit [Fintype M] [Nonempty R] in
private lemma no_query (s : Program M R C K W) (g : M → R) (H : M → K)
    (answer : DB M R → C → Option K) (p p' : M → Prop) (v : St M R W)
    (h : s.countP Gate.isG = 0) :
    execute s (simGate p g H answer) v = execute s (simGate p' g H answer) v := by
  induction s generalizing v with
  | nil => rfl
  | cons t s ih =>
    cases t <;> simp only [List.countP_cons, Gate.isG, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.succ_ne_zero] at h
    all_goals exact ih _ h

private lemma compare_test (E : M → R → C) (m : M) (g : M → R) (H : M → K)
    (answer : DB M R → C → Option K) (s : Program M R C K W)
    (u : St M R W) (hu : mass u = 1) (win : DB M R × W → Prop) :
    |mass (cut win (execute s (simGate (· = m) g H answer) u)) -
     mass (cut win (execute s (simGate (fun x => E x (g x) = E m (g m)) g H answer) u))| ≤
      if s.countP Gate.isG ≠ 0 ∧ coll E g m then 1 else 0 := by
  split
  · have he (p : M → Prop) := event_range (execute s (simGate p g H answer) u)
      win ((fold_mass s _ u (sim_iso p g H answer)).trans hu)
    obtain ⟨al,au⟩ := he (· = m)
    obtain ⟨bl,bu⟩ := he (fun x => E x (g x) = E m (g m))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i hc
    by_cases h : s.countP Gate.isG = 0
    · rw [no_query s g H answer (· = m) (fun x => E x (g x) = E m (g m)) u h]
      simp
    · have ht : (fun x => E x (g x) = E m (g m)) = (fun x => x = m) := by
        funext x
        exact propext ⟨fun he => by_contra fun hn => hc ⟨h,x,hn,he⟩, fun hx => by rw [hx]⟩
      rw [ht]; simp

/-- Comparison before any averaging. The last summand is the public test's cost. -/
theorem compare_fixed (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) {δ p : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E x r = c) ≤ p)
    (s : Program M R C K W) (v : Vec W) (hv : mass v = 1) (win : DB M R × W → Prop) :
    |mass (cut win (execute s (exactGate E D m (E m (g m)) g H) (blank v))) -
     mass (cut win (execute s (simGate (fun x => E x (g x) = E m (g m)) g H
        (publicAns E (E m (g m)) H)) (blank v)))| ≤
       (2*(s.countP Gate.isG : ℝ)^2 - s.countP Gate.isG) * (2 * Real.sqrt (2*δ))^2 +
       (s.countP Gate.isD : ℝ) * (2 * Real.sqrt (2*p)) +
       (if s.countP Gate.isG ≠ 0 ∧ coll E g m then 1 else 0) := by
  let c := E m (g m)
  have hu : mass (blank (M:=M) (R:=R) v) = 1 := (blank_mass v).trans hv
  have h1 := hybrid_bound s (exactGate E D m c g H)
    (simGate (· = m) g H (secret E D m c H)) Gate.isD (blank v) win (2 * Real.sqrt (2*p))
    hu (exact_iso _ _ _ _ _ _) (sim_iso _ _ _ _)
    (by
      intro t ht
      cases t <;> try contradiction
      exact dOp_bound E D m c H _ hp0 hp)
    (by intro t ht; cases t <;> first | rfl | contradiction)
  have h2 := compare_checks E D m c g H h0 h s v hv win
  have h3 := compare_test E m g H (publicAns E c H) s (blank v) hu win
  rw [add_comm (_ * (2 * Real.sqrt (2*δ))^2)]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h1 h2)) h3)

end FO
