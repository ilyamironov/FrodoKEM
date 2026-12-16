import FO.TreeSector
import FO.TreeHybrid

/-!
# Adaptive comparison at fixed randomness

The continuation may depend on an intermediate measurement. Equality of
the challenge predicates outside a collision still holds on the full domain.
Each error is charged to the largest corresponding count along a path.
-/
noncomputable section
open scoped Classical
namespace FO
variable {T W I M R C K : Type}

lemma tree_range [Fintype I] (s : Tree T W) (L : T → Vec I → Vec I) (obs : I → W)
    (win : W → Prop) (u : Vec I) (hL : ∀ t, Iso (L t)) :
    0 ≤ s.eval L obs win u ∧ s.eval L obs win u ≤ mass u := by
  induction s generalizing u with
  | stop =>
    simp only [Tree.eval]
    refine ⟨mass_nonneg _, ?_⟩
    rw [← mag_sq, ← mag_sq u]
    exact pow_le_pow_left₀ (mag_nonneg _) (mag_cut_le _ _) _
  | step t s ih =>
    simpa only [Tree.eval, (hL t).2] using ih (L t u)
  | branch p a b ia ib =>
    simp only [Tree.eval]
    obtain ⟨ha,ha'⟩ := ia (cut (p ∘ obs) u)
    obtain ⟨hb,hb'⟩ := ib (cut (fun i => ¬p (obs i)) u)
    exact ⟨add_nonneg ha hb, (add_le_add ha' hb').trans_eq (mass_split (p ∘ obs) u)⟩

lemma tree_skip [Fintype I] (s : Tree T W) (L R : T → Vec I → Vec I)
    (obs : I → W) (win : W → Prop) (u : Vec I) (active : T → Bool)
    (h : s.cost active = 0) (hi : ∀ t, active t = false → L t = R t) :
    s.eval L obs win u = s.eval R obs win u := by
  induction s generalizing u with
  | stop => rfl
  | step t s ih =>
    cases ht : active t with
    | true => simp [Tree.cost, ht] at h
    | false =>
      simp only [Tree.cost, ht, Bool.false_eq_true, ite_false, zero_add] at h
      simp only [Tree.eval, hi t ht]
      exact ih _ h
  | branch p a b ia ib =>
    simp only [Tree.cost] at h
    exact congrArg₂ (· + ·) (ia _ (by omega)) (ib _ (by omega))

variable [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

lemma tree_test (E : M → R → C) (m : M) (g : M → R) (H : M → K)
    (answer : DB M R → C → Option K) (s : Tree (Gate M R C K W) W)
    (u : St M R W) (hu : mass u = 1) (win : W → Prop) :
    |s.eval (simGate (· = m) g H answer) Prod.snd win u -
     s.eval (simGate (fun x => E x (g x) = E m (g m)) g H answer) Prod.snd win u| ≤
      if s.cost Gate.isG ≠ 0 ∧ coll E g m then 1 else 0 := by
  split
  · have he (p : M → Prop) := tree_range s _ Prod.snd win u (sim_iso p g H answer)
    obtain ⟨al,au⟩ := he (· = m)
    obtain ⟨bl,bu⟩ := he (fun x => E x (g x) = E m (g m))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i hc
    by_cases h : s.cost Gate.isG = 0
    · rw [tree_skip s (simGate (· = m) g H answer)
          (simGate (fun x => E x (g x) = E m (g m)) g H answer) Prod.snd win u Gate.isG h
          (by intro t ht; cases t <;> first | rfl | contradiction)]
      simp
    · have ht : (fun x => E x (g x) = E m (g m)) = (fun x => x = m) := by
        funext x
        exact propext ⟨fun he => by_contra fun hn => hc ⟨h,x,hn,he⟩, fun hx => by rw [hx]⟩
      rw [ht]; simp

theorem tree_compare (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) {δ p : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E x r = c) ≤ p)
    (s : Tree (Gate M R C K W) W) (v : Vec W) (hv : mass v = 1) (win : W → Prop)
    {q n : ℕ} (hg : s.cost Gate.isG ≤ q) (hn : s.cost Gate.isD ≤ n) :
    |s.eval (exactGate E D m (E m (g m)) g H) Prod.snd win (blank v) -
     s.eval (simGate (fun x => E x (g x) = E m (g m)) g H
        (publicAns E (E m (g m)) H)) Prod.snd win (blank v)| ≤
       (2*(q:ℝ)^2 - q) * (2 * Real.sqrt (2*δ))^2 +
       (n:ℝ) * (2 * Real.sqrt (2*p)) +
       (if q ≠ 0 ∧ coll E g m then 1 else 0) := by
  let c := E m (g m)
  have hu : mass (blank (M:=M) (R:=R) v) = 1 := (blank_mass v).trans hv
  have h1 := tree_hybrid s (exactGate E D m c g H)
    (simGate (· = m) g H (secret E D m c H)) Gate.isD Prod.snd win (blank v)
    (2 * Real.sqrt (2*p)) hu (by positivity) (exact_iso _ _ _ _ _ _) (sim_iso _ _ _ _)
    (by
      intro t ht
      cases t <;> try contradiction
      exact dOp_bound_scaled E D m c H _ hp0 hp)
    (by intro t ht; cases t <;> first | rfl | contradiction)
  have h2 := tree_sector s (transition E D m c g H h0 h) Prod.snd win (blank v) hu
    (clean_start E D m v) (by positivity)
  have h3 := tree_test E m g H (publicAns E c H) s (blank v) hu win
  have hx : (if s.cost Gate.isG ≠ 0 ∧ coll E g m then (1:ℝ) else 0) ≤
      (if q ≠ 0 ∧ coll E g m then 1 else 0) := by
    split <;> split <;> norm_num
    rename_i hyes hno
    exact False.elim (hno ⟨fun e => hyes.1 (Nat.eq_zero_of_le_zero (e ▸ hg)), hyes.2⟩)
  rw [add_comm (_ * (2 * Real.sqrt (2*δ))^2)]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add
      (h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)))
      (h2.trans (mul_le_mul_of_nonneg_right (poly_mono hg) (sq_nonneg _))))) (h3.trans hx))

end FO
