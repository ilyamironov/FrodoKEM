import FO.Purify
import FO.Circuit
import FO.Rotation

/-!
# Exact simulation before approximation

Isometries on the private workspace commute with the table encoding. For a
query, temporarily reflecting its designated cell makes the amplitude vanish
on every label except the very value used by the original classical function.
The address can also specify that no private label is needed.
-/

noncomputable section
open scoped Classical
namespace FO

variable {M R W C K X Y : Type}

section Work

variable [Fintype W] {A : Vec W → Vec W}

private lemma mass_mix (u v : Vec W) (a : ℝ) :
    mass (u - a • v) = (1-a) * mass u + a * mass (u-v) + (a^2-a) * mass v := by
  simp only [mass, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma scale_iso (h : Iso A) (v : Vec W) (a : ℝ) :
    A (a • v) = a • A v := by
  have hz : mass (A (a • v) - a • A v) = 0 := by
    rw [mass_mix, ← h.1, h.2, h.2, h.2, ← mass_mix, sub_self]
    simp [mass]
  funext w
  have hw := Finset.single_le_sum
    (f := fun i => (A (a • v) i - (a • A v) i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ w)
  change _ ≤ mass (A (a • v) - a • A v) at hw
  rw [hz] at hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _)))

private lemma sum_iso {I : Type} [Fintype I] (h : Iso A) (v : I → Vec W) :
    A (∑ i, v i) = ∑ i, A (v i) := by
  have addA (u w : Vec W) : A (u + w) = A u + A w :=
    sub_eq_iff_eq_add.mp (by rw [← h.1, add_sub_cancel_right])
  let B : Vec W →+ Vec W := {
    toFun := A
    map_zero' := by simpa using h.1 0 0
    map_add' := addA }
  exact map_sum B v Finset.univ

lemma row_pure [Fintype M] [DecidableEq M] [Fintype R]
    (h : Iso A) (u : (M → R) → Vec W) :
    row A (pureTable u) = pureTable (fun t => A (u t)) := by
  funext ⟨d,w⟩
  have hrow : (fun w => pureTable u (d,w)) =
      (Real.sqrt (Fintype.card (M → R)))⁻¹ • ∑ t, encode t d • u t := by
    funext w
    simp [pureTable, Finset.sum_apply]
  change A (fun w => pureTable u (d,w)) w = _
  rw [hrow, scale_iso h, sum_iso h]
  simp [scale_iso h, pureTable, Finset.sum_apply]

end Work

variable [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]

private lemma probe_pure (a : Probe X Y W) (s : X → Option M)
    (lookupD : DB M R → X → Y) (lookupT : (M → R) → X → Y)
    (agree : ∀ d t x, (∀ y, s x = some y → d y = some (t y)) → lookupD d x = lookupT t x)
    (u : (M → R) → Vec W) :
    rot (s ∘ a.addr) (readDB a lookupD (rot (s ∘ a.addr) (pureTable u))) =
    pureTable (fun t => readW a (lookupT t) (u t)) := by
  suffices h : readDB a lookupD (rot (s ∘ a.addr) (pureTable u)) =
      rot (s ∘ a.addr) (pureTable (fun t => readW a (lookupT t) (u t))) by
    rw [h, rot_twice]
  funext ⟨d,w⟩
  let w' := a.act (lookupD d (a.addr w)) w
  have ha : a.addr w' = a.addr w := a.fixed _ _
  change rot _ _ (d,w') = _
  cases hx : s (a.addr w) with
  | none =>
    simp only [rot, Function.comp_apply, ha, hx, pureTable, readW]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have eq := agree d t (a.addr w) (fun y hy => by simp [hx] at hy)
    simp only [w', eq]
  | some x =>
    rw [pure_rot _ _ _ _ x (by simp only [Function.comp_apply, ha, hx]),
        pure_rot (s ∘ a.addr) _ d w x hx]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : d x = some (t x)
    · have eq := agree d t (a.addr w) (by
        intro y hy
        rw [hx, Option.some.injEq] at hy
        subst y
        exact ht)
      simp only [readW, w', eq]
    · simp [ht]

lemma gOp_pure (m : M) (g : M → R) (a : Probe M R W) (u : (M → R) → Vec W) :
    gOp (fun x => x = m) g a (pureTable u) =
      pureTable (fun t => readW a (Function.update t m (g m)) (u t)) := by
  let test := fun x : M => x = m
  refine probe_pure a.withBlank (fun x => @ite _ (test x) (Classical.propDecidable _) none (some x))
    (fun d x => @ite _ (test x) (Classical.propDecidable _) (some (g x)) (d x))
    (fun t y => some (Function.update t m (g m) y)) ?_ u
  intro d t x h
  simp only [test] at *
  by_cases hx : x = m
  · subst x; simp
  · simp [hx, h x (ite_eq_right hx)]

omit [Fintype M] [Fintype R] [Nonempty R] in
private lemma secret_agree (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (d : DB M R) (t : M → R) (c : C)
    (h : ∀ x, cand D m (E m (g m)) c = some x → d x = some (t x)) :
    secret E D m (E m (g m)) H d c =
      explicitAns E D (E m (g m)) (Function.update t m (g m)) H c := by
  by_cases hc : c = E m (g m)
  · simp [secret, explicitAns, accept, cand, hc]
  by_cases hm : D c = some m
  · simp [secret, explicitAns, accept, cand, hc, hm, Ne.symm hc]
  have heq : cand D m (E m (g m)) c = D c := by simp [cand, hc, hm]
  have he : accept E D m (E m (g m)) d c ↔
      ∃ x, D c = some x ∧ E x (Function.update t m (g m) x) = c := by
    simp only [accept, heq]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have hxm : x ≠ m := fun eq => hm (eq ▸ hx)
    simp [hit, h x (heq.trans hx), Function.update_of_ne hxm]
  simp only [secret, explicitAns, hc, ite_false, he]

lemma dOp_pure (E : M → R → C) (D : C → Option M) (m : M) (g : M → R)
    (H : M → K) (a : Probe C (Option K) W) (u : (M → R) → Vec W) :
    dOp E D m (E m (g m)) H a (pureTable u) =
      pureTable (fun t =>
        readW a (explicitAns E D (E m (g m)) (Function.update t m (g m)) H) (u t)) := by
  exact probe_pure a (cand D m (E m (g m))) (secret E D m (E m (g m)) H)
    (fun t => explicitAns E D (E m (g m)) (Function.update t m (g m)) H)
    (secret_agree E D m g H) u

end FO
