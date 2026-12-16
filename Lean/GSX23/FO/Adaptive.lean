import FO.TreeCompare
import FO.TreeExact
import FO.Standard

/-!
# The comparison with adaptive control flow

The adversary may use a different continuation, including a different
order and number of queries, after each projective measurement. The
challenger samples two independent, complete random functions. The
passive syntax has only local gates, measurements and XOR requests.
-/
noncomputable section
open scoped Classical
namespace FO.Adaptive

variable {P S M R C K W : Type} [Fintype W]

structure Source (M R C K W : Type) [Fintype W] where
  init : CVec W
  unit : cmass init = 1
  code : Tree (CGate M R C K W) W
  guess : W → Bool

abbrev Attacker (P M R C K W : Type) [Fintype W] :=
  P → C → K → Source M R C K W

def allowed (k0 : K) (hx : CoinXor K k0) (A : Attacker P M R C K W)
    (q h n : ℕ) : Prop :=
  ∀ pub c k, let t := (A pub c k).code
             t.cost CGate.isG ≤ q ∧ t.cost CGate.isH ≤ h ∧ t.cost CGate.isD ≤ n ∧
             t.All (CGate.Valid k0 hx)

def actual (E : M → R → C) (D : C → Option M) (A : C → K → Source M R C K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  a.code.ceval (crawGate g ρ.1 (explicitAns E D c g ρ.1)) id
    (fun w => a.guess w = ρ.2.1) a.init

variable [Fintype M] [DecidableEq M] [Fintype R] [Fintype K] [Fintype S]

structure Target (M R K W : Type) [Fintype M] [DecidableEq M] [Fintype R] [Fintype K]
    [Fintype W] where
  init : Vec (K × R × DB M R × W × Bool)
  unit : mass init = 1
  code : Tree (XorGate M R K (DB M R × W × Bool)) (W × Bool)
  guess : W × Bool → Bool

abbrev PassiveAdversary (P M R C K W : Type) [Fintype M] [DecidableEq M]
    [Fintype R] [Fintype K] [Fintype W] := P → C → K → Target M R K W

def budget (B : PassiveAdversary P M R C K W) (q h : ℕ) : Prop :=
  ∀ pub c k, let t := (B pub c k).code
             t.cost XorGate.isG ≤ q ∧ t.cost XorGate.isH ≤ h

def passive (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (E : M → R → C) (B : C → K → Target M R K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let b := B (E m (g m)) (presented m ρ)
  b.code.eval (xorGate k0 hx r0 gx g ρ.1) (fun z => z.2.2.2)
    (fun z => b.guess z = ρ.2.1) b.init

def explicitAdv (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    (A : Attacker P M R C K W) : ℝ :=
  advantage (fun i => actual (E (pk i)) (D i) (A (pk i)))

def implicitAdv (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (pk : S → P) (E : P → M → R → C) (B : PassiveAdversary P M R C K W) : ℝ :=
  advantage (fun i => passive k0 hx r0 gx (E (pk i)) (B (pk i)))

variable [Nonempty R]

def ideal (E : M → R → C) (D : C → Option M) (A : C → K → Source M R C K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  (realTree a.code).eval (exactGate E D m c g ρ.1) Prod.snd
    (fun z => a.guess z.1 = ρ.2.1) (blank (realify a.init))

omit [Fintype K] in
theorem ideal_avg (E : M → R → C) (D : C → Option M)
    (A : C → K → Source M R C K W) (m : M) (ρ : Coins M K) :
    avg (fun g => ideal E D A g m ρ) = avg (fun g => actual E D A g m ρ) := by
  refine Eq.trans ?_ (split_avg m (fun g => actual E D A g m ρ))
  congr 1
  funext g
  let a := A (E m (g m)) (presented m ρ)
  refine (tree_exact_run E D m g ρ.1 (realTree a.code) (realify a.init)
    (fun w => a.guess w.1 = ρ.2.1)).trans ?_
  congr 1
  funext t
  simp only [actual, Function.update_self]
  exact tree_real_prob a.code _ _ _ _ (fun w => a.guess w = ρ.2.1)

lemma ideal_game (E : M → R → C) (D : C → Option M) (A : C → K → Source M R C K W) :
    avg (fun g => avg (fun m => avg (ideal E D A g m))) =
    avg (fun g => avg (fun m => avg (actual E D A g m))) := by
  rw [avg_comm (fun g m => avg (ideal E D A g m)),
      avg_comm (fun g m => avg (actual E D A g m))]
  congr 1
  funext m
  rw [avg_comm (fun g => ideal E D A g m), avg_comm (fun g => actual E D A g m)]
  simp_rw [ideal_avg]

variable [Nonempty K]

/-- This construction takes neither a decryption key nor the hidden message.
The dummy address m0 is an arbitrary fixed element of the message space. -/
def compiler (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (A : Attacker P M R C K W) :
    PassiveAdversary P M R C K W := fun pub c k =>
  let a := A pub c k
  { init := uniformScratch (inject0 r0 (blank (realify a.init)))
    unit := by rw [uniformScratch_mass, mass_inject, blank_mass, realify_mass, a.unit]
    code := xorTree k0 hx r0 gx m0 (E pub) c (realTree a.code)
    guess := fun z => a.guess z.1 }

theorem compiler_budget (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (A : Attacker P M R C K W)
    {q h n : ℕ} (ha : allowed k0 hx A q h n) :
    budget (compiler k0 hx r0 gx m0 E A) (2*q) (h+n) := by
  intro pub c k
  obtain ⟨hg,hh,hd,_⟩ := ha pub c k
  simp only [compiler, xorTree_g, realTree_costG]
  refine ⟨Nat.mul_le_mul_left 2 hg, (xorTree_h _ _ _ _ _ _ _ _).trans ?_⟩
  rw [realTree_costH, realTree_costD]
  exact Nat.add_le_add hh hd

private theorem trial (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : P → M → R → C) (D : C → Option M) (A : Attacker P M R C K W)
    {q h n : ℕ} (ha : allowed k0 hx A q h n)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K) {δ p : ℝ} (h0 : 0 ≤ δ)
    (hd : ∀ x, frac (fun r => D (E pub x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E pub x r = c) ≤ p) :
    |ideal (E pub) D (A pub) g m ρ -
      passive k0 hx r0 gx (E pub) (compiler k0 hx r0 gx m0 E A pub) g m ρ| ≤
      (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ))^2 + (n:ℝ)*(2*Real.sqrt (2*p)) +
      (if q ≠ 0 ∧ coll (E pub) g m then 1 else 0) := by
  let c := E pub m (g m)
  let a := A pub c (presented m ρ)
  let win := fun z : W × Bool => a.guess z.1 = ρ.2.1
  obtain ⟨hg,_,hn,hv⟩ := ha pub c (presented m ρ)
  have he := xorTree_correct k0 hx r0 gx m0 (E pub) c (realTree a.code)
    (realTree_valid k0 hx a.code hv) g ρ.1 (blank (realify a.init)) win
  simp only [passive, compiler]
  rw [he]
  exact tree_compare (E pub) D m g ρ.1 h0 hd hp0 hp (realTree a.code) (realify a.init)
    ((realify_mass _).trans a.unit) win ((realTree_costG _).trans_le hg)
    ((realTree_costD _).trans_le hn)

variable [Nonempty S] [Nonempty M]

/-- Quantitative advantage and worst-case path budgets hold for the same
passive compiler. The key-generation seed is never a compiler input. -/
theorem security (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (A : Attacker P M R C K W) {q h n : ℕ} (ha : allowed k0 hx A q h n) :
    explicitAdv pk E D A ≤ implicitAdv k0 hx r0 gx pk E (compiler k0 hx r0 gx m0 E A) +
      16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s := by
  let L := fun i g m => avg (ideal (E (pk i)) (D i) (A (pk i)) g m)
  let B := fun i g m => avg (passive k0 hx r0 gx (E (pk i))
    (compiler k0 hx r0 gx m0 E A (pk i)) g m)
  unfold explicitAdv advantage
  simp_rw [← ideal_game]
  refine finish (fun i => E (pk i)) D par.err par.peak q n L B par.correct
    par.err_nn par.peak_nn ?_ par.mean_err par.mean_peak par.root_nn
  intro i g m
  refine (avg_abs_sub_le _ _).trans ?_
  refine le_trans (avg_mono (fun ρ => trial k0 hx r0 gx m0 E (D i) A ha (pk i) g m ρ
    (par.err_nn i) (par.correct i) (par.peak_nn i) (par.spread i))) ?_
  exact le_of_eq (avg_const _)

end FO.Adaptive
