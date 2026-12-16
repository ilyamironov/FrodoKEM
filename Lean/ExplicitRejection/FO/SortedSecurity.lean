import FO.AdaptiveBits
import FO.Sorted
import FO.TreeCompare

/-!
# Security of the deterministic sorted search

Any matching entry in a good database decrypts to the correct message.
The sector argument therefore applies to the first match in the ordered
list, even when other databases have conflicting matches.
-/
noncomputable section
open scoped Classical
namespace FO.Poly
open FO.Adaptive
variable {P S M R C K W : Type} [Fintype M] [LinearOrder M] [DecidableEq C]

def fastAns (E : M → R → C) (c0 : C) (H : M → K) (d : DB M R) (c : C) : Option K :=
  if c = c0 then none else (firstMatch E c (entries d)).map H

lemma secret_eq_fast (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (H : M → K) (d : DB M R) (c : C) (hm : d m = none) (hb : ¬bad E D d) :
    secret E D m c0 H d c = fastAns E c0 H d c := by
  by_cases hc : c = c0
  · simp [secret, fastAns, accept, cand, hc]
  unfold secret fastAns
  rw [ite_eq_right hc]
  cases hf : firstMatch E c (entries d) with
  | none =>
    have ha : ¬accept E D m c0 d c := by
      rintro ⟨x, _, hx⟩
      exact (firstMatch_none E c d).mp hf ⟨x, hx⟩
    rw [ite_eq_right ha]
    rfl
  | some x =>
    obtain ⟨r,hr,her⟩ := firstMatch_spec E c d hf
    have hdec : D c = some x := by
      rw [← her]
      exact by_contra fun h => hb ⟨x,r,hr,h⟩
    have hne : x ≠ m := by
      intro he
      rw [he, hm] at hr
      contradiction
    have ha : accept E D m c0 d c :=
      ⟨x, by simp [cand, hc, hdec, hne], r, hr, her⟩
    rw [ite_eq_left ha, hdec]

variable [Fintype R] [Nonempty R] [Fintype W]

private def sortedTransition (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (g : M → R) (H : M → K) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ) (t : Gate M R C K W) :
    Step (dirty (W:=W) E D m) (2 * Real.sqrt (2*δ)) where
  L := simGate (· = m) g H (secret E D m c0 H) t
  R := simGate (· = m) g H (fastAns E c0 H) t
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
        simp only [cut, simGate, readDB, secret_eq_fast E D m c0 H d _ hc.1 hc.2]

theorem tree_compare_sorted (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) {δ p : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ x, frac (fun r => D (E x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E x r = c) ≤ p)
    (s : Tree (Gate M R C K W) W) (v : Vec W) (hv : mass v = 1) (win : W → Prop)
    {q n : ℕ} (hg : s.cost Gate.isG ≤ q) (hn : s.cost Gate.isD ≤ n) :
    |s.eval (exactGate E D m (E m (g m)) g H) Prod.snd win (blank v) -
     s.eval (simGate (fun x => E x (g x) = E m (g m)) g H
        (fastAns E (E m (g m)) H)) Prod.snd win (blank v)| ≤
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
  have h2 := tree_sector s (sortedTransition E D m c g H h0 h) Prod.snd win (blank v) hu
    (clean_start E D m v) (by positivity)
  have h3 := tree_test E m g H (fastAns E c H) s (blank v) hu win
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

def fastTrial (E : M → R → C) (A : C → K → Source M R C K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  (realTree a.code).eval (simGate (fun x => E x (g x) = c) g ρ.1 (fastAns E c ρ.1)) Prod.snd
    (fun z => a.guess z.1 = ρ.2.1) (blank (realify a.init))

private theorem sorted_trial (k0 : K) (hx : CoinXor K k0)
    (E : P → M → R → C) (D : C → Option M) (A : Attacker P M R C K W)
    {q h n : ℕ} (ha : allowed k0 hx A q h n)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K) {δ p : ℝ} (h0 : 0 ≤ δ)
    (hd : ∀ x, frac (fun r => D (E pub x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E pub x r = c) ≤ p) :
    |ideal (E pub) D (A pub) g m ρ -
      fastTrial (E pub) (A pub) g m ρ| ≤
      (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ))^2 + (n:ℝ)*(2*Real.sqrt (2*p)) +
      (if q ≠ 0 ∧ coll (E pub) g m then 1 else 0) := by
  let c := E pub m (g m)
  let a := A pub c (presented m ρ)
  let win := fun z : W × Bool => a.guess z.1 = ρ.2.1
  obtain ⟨hg,_,hn,_⟩ := ha pub c (presented m ρ)
  exact tree_compare_sorted (E pub) D m g ρ.1 h0 hd hp0 hp (realTree a.code) (realify a.init)
    ((realify_mass _).trans a.unit) win ((realTree_costG _).trans_le hg)
    ((realTree_costD _).trans_le hn)

variable [Fintype K] [Fintype S] [Nonempty K] [Nonempty S] [Nonempty M]

/-- Advantage bound for the deterministic first-match rule. -/
theorem fast_security (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (k0 : K) (hx : CoinXor K k0)
    (A : Attacker P M R C K W) {q h n : ℕ} (ha : allowed k0 hx A q h n) :
    explicitAdv pk E D A ≤ advantage (fun i => fastTrial (E (pk i)) (A (pk i))) +
      16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s := by
  let L := fun i g m => avg (ideal (E (pk i)) (D i) (A (pk i)) g m)
  let B := fun i g m => avg (fastTrial (E (pk i)) (A (pk i)) g m)
  unfold explicitAdv advantage
  simp_rw [← ideal_game]
  refine finish (fun i => E (pk i)) D par.err par.peak q n L B par.correct
    par.err_nn par.peak_nn ?_ par.mean_err par.mean_peak par.root_nn
  intro i g m
  refine (avg_abs_sub_le _ _).trans ?_
  refine le_trans (avg_mono (fun ρ => sorted_trial k0 hx E (D i) A ha (pk i) g m ρ
    (par.err_nn i) (par.correct i) (par.peak_nn i) (par.spread i))) ?_
  exact le_of_eq (avg_const _)

end FO.Poly
