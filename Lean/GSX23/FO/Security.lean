import FO.Compare
import FO.Compile
import FO.Run
import FO.Finish

/-!
# The single-challenge games and their reduction

A key pair is generated from a uniform seed S. The public key has type P.
The adversary is chosen before sampling any randomness. Its circuit, initial
state, and output test may depend on the public input (pk, ciphertext, key).
The probability spaces below are ordinary finite spaces of full functions.
Only the proof of the comparison introduces a second table.
-/
noncomputable section
open scoped Classical
namespace FO

variable {P S M R C K W I : Type}

structure Attack (M R C K W : Type) [Fintype W] where
  init : Vec W
  unit : mass init = 1
  code : Program M R C K W
  guess : W → Bool

structure PassiveAttack (M R K I : Type) [Fintype I] where
  init : Vec I
  unit : mass init = 1
  code : List (Passive M R K I)
  guess : I → Bool

abbrev CCA (P M R C K W : Type) [Fintype W] := P → C → K → Attack M R C K W
abbrev CPA (P M R C K I : Type) [Fintype I] := P → C → K → PassiveAttack M R K I
abbrev Coins (M K : Type) := (M → K) × Bool × K

/-- The challenge bit is true for a real key. -/
def presented (m : M) (ρ : Coins M K) : K :=
  if ρ.2.1 then ρ.1 m else ρ.2.2

variable [Fintype W] [Fintype I]

def bounded (A : CCA P M R C K W) (q h n : ℕ) : Prop :=
  ∀ pk c k, let s := (A pk c k).code
            s.countP Gate.isG ≤ q ∧ s.countP Gate.isH ≤ h ∧ s.countP Gate.isD ≤ n

def passiveBounded (B : CPA P M R C K I) (q h : ℕ) : Prop :=
  ∀ pk c k, let s := (B pk c k).code
            s.countP Passive.isG ≤ q ∧ s.countP Passive.isH ≤ h

def explicitTrial (E : M → R → C) (D : C → Option M) (A : C → K → Attack M R C K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  mass (cut (fun w => a.guess w = ρ.2.1)
    (execute a.code (rawGate g ρ.1 (explicitAns E D c g ρ.1)) a.init))

def passiveTrial (E : M → R → C) (B : C → K → PassiveAttack M R K I)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let b := B (E m (g m)) (presented m ρ)
  mass (cut (fun w => b.guess w = ρ.2.1)
    (execute b.code (passiveGate g ρ.1) b.init))

variable [Fintype S] [Fintype M] [DecidableEq M] [Fintype R] [Fintype K]

def advantage (T : S → (M → R) → M → Coins M K → ℝ) : ℝ :=
  |avg (fun seed => avg (fun g => avg (fun m => avg (T seed g m)))) - 1/2|

def explicitCCA (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    (A : CCA P M R C K W) : ℝ :=
  advantage (fun s => explicitTrial (E (pk s)) (D s) (A (pk s)))

/-- Both rejection rules have exactly this same passive game. -/
def implicitCPA (pk : S → P) (E : P → M → R → C) (B : CPA P M R C K I) : ℝ :=
  advantage (fun s => passiveTrial (E (pk s)) (B (pk s)))

variable [Nonempty R]

/-- The output of this compiler receives only the public challenge and has
no syntax for making a decapsulation query. -/
def reduce (r0 : R) (gx : CoinXor R r0) (m0 : M) (E : P → M → R → C)
    (A : CCA P M R C K W) : CPA P M R C K (Big M R W) := fun pk c k =>
  let a := A pk c k
  { init := inject0 r0 (blank a.init)
    unit := by rw [mass_inject, blank_mass, a.unit]
    code := compile r0 gx m0 (E pk) c a.code
    guess := fun z => a.guess z.2.2 }

omit [Fintype K] in
theorem reduce_cost (r0 : R) (gx : CoinXor R r0) (m0 : M) (E : P → M → R → C)
    (A : CCA P M R C K W) {q h n : ℕ} (ha : bounded A q h n) :
    passiveBounded (reduce r0 gx m0 E A) (2*q) (h+n) := by
  intro pk c k
  obtain ⟨hg,hh,hd⟩ := ha pk c k
  simp only [reduce, compile_g, compile_h]
  exact ⟨Nat.mul_le_mul_left 2 hg, Nat.add_le_add hh hd⟩

def splitTrial (E : M → R → C) (D : C → Option M) (A : C → K → Attack M R C K W)
    (g : M → R) (m : M) (ρ : Coins M K) : ℝ :=
  let c := E m (g m)
  let a := A c (presented m ρ)
  mass (cut (fun z => a.guess z.2 = ρ.2.1)
    (execute a.code (exactGate E D m c g ρ.1) (blank a.init)))

omit [Fintype K] in
lemma split_trial_avg (E : M → R → C) (D : C → Option M) (A : C → K → Attack M R C K W)
    (m : M) (ρ : Coins M K) :
    avg (fun g => splitTrial E D A g m ρ) = avg (fun g => explicitTrial E D A g m ρ) := by
  refine Eq.trans ?_ (split_avg m (fun g => explicitTrial E D A g m ρ))
  congr 1
  funext g
  let a := A (E m (g m)) (presented m ρ)
  refine (exact_run E D m g ρ.1 a.code a.init (fun w => a.guess w = ρ.2.1)).trans ?_
  congr 1
  funext t
  simp only [explicitTrial, Function.update_self, a]

lemma split_game (E : M → R → C) (D : C → Option M) (A : C → K → Attack M R C K W) :
    avg (fun g => avg (fun m => avg (splitTrial E D A g m))) =
    avg (fun g => avg (fun m => avg (explicitTrial E D A g m))) := by
  rw [avg_comm (fun g m => avg (splitTrial E D A g m)),
      avg_comm (fun g m => avg (explicitTrial E D A g m))]
  congr 1
  funext m
  rw [avg_comm (fun g => splitTrial E D A g m), avg_comm (fun g => explicitTrial E D A g m)]
  simp_rw [split_trial_avg]

lemma poly_mono {i j : ℕ} (h : i ≤ j) :
    2 * (i:ℝ)^2 - i ≤ 2 * (j:ℝ)^2 - j := by
  rcases eq_or_lt_of_le h with h|h
  · exact le_of_eq (by rw [h])
  have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

omit [Fintype K] in
private lemma trial_bound (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (E : P → M → R → C) (D : C → Option M) (A : CCA P M R C K W)
    {q h n : ℕ} (ha : bounded A q h n)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K)
    {δ p : ℝ} (h0 : 0 ≤ δ)
    (hd : ∀ x, frac (fun r => D (E pub x r) ≠ some x) ≤ δ)
    (hp0 : 0 ≤ p) (hp : ∀ x c, frac (fun r => E pub x r = c) ≤ p) :
    |splitTrial (E pub) D (A pub) g m ρ -
      passiveTrial (E pub) (reduce r0 gx m0 E A pub) g m ρ| ≤
      (2*(q:ℝ)^2-q)*(2*Real.sqrt (2*δ))^2 + (n:ℝ)*(2*Real.sqrt (2*p)) +
      (if q ≠ 0 ∧ coll (E pub) g m then 1 else 0) := by
  let c := E pub m (g m)
  let a := A pub c (presented m ρ)
  have ht := compare_fixed (E pub) D m g ρ.1 h0 hd hp0 hp a.code a.init a.unit
    (fun z => a.guess z.2 = ρ.2.1)
  obtain ⟨hg, _, hn⟩ := ha pub c (presented m ρ)
  change a.code.countP Gate.isG ≤ q at hg
  change a.code.countP Gate.isD ≤ n at hn
  simp only [passiveTrial, reduce, compile_correct]
  rw [cut_inject r0 (fun z : DB M R × W => a.guess z.2 = ρ.2.1), mass_inject]
  apply ht.trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (poly_mono hg) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))) ?_
  split <;> split <;> norm_num
  rename_i h1 h2
  exact False.elim (h2 ⟨fun e => h1.1 (Nat.eq_zero_of_le_zero (e ▸ hg)), h1.2⟩)

variable [Nonempty S] [Nonempty M] [Nonempty K]

/-- Correctness and spread are upper bounds, averaged over key-generation
coins. The parameter s is the square root of the spread bound. -/
structure Parameters (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    (delta s : ℝ) where
  err : S → ℝ
  peak : S → ℝ
  err_nn : ∀ i, 0 ≤ err i
  peak_nn : ∀ i, 0 ≤ peak i
  correct : ∀ i x, frac (fun r => D i (E (pk i) x r) ≠ some x) ≤ err i
  spread : ∀ i x c, frac (fun r => E (pk i) x r = c) ≤ peak i
  mean_err : avg err ≤ delta
  mean_peak : avg peak ≤ s^2
  root_nn : 0 ≤ s

/-- Main quantitative result. The very same passive circuit works for all
secret keys compatible with its public input. -/
theorem security (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (A : CCA P M R C K W) {q h n : ℕ} (ha : bounded A q h n) :
    explicitCCA pk E D A ≤ implicitCPA pk E (reduce r0 gx m0 E A) +
      16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s := by
  let L := fun i g m => avg (splitTrial (E (pk i)) (D i) (A (pk i)) g m)
  let B := fun i g m => avg (passiveTrial (E (pk i)) (reduce r0 gx m0 E A (pk i)) g m)
  unfold explicitCCA advantage
  simp_rw [← split_game]
  refine finish (fun i => E (pk i)) D par.err par.peak q n L B par.correct
    par.err_nn par.peak_nn ?_ par.mean_err par.mean_peak par.root_nn
  intro i g m
  refine (avg_abs_sub_le _ _).trans ?_
  refine le_trans (avg_mono (fun ρ => trial_bound r0 gx m0 E (D i) A ha (pk i) g m ρ
    (par.err_nn i) (par.correct i) (par.peak_nn i) (par.spread i))) ?_
  exact le_of_eq (avg_const _)

theorem reduction (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    {delta s : ℝ} (par : Parameters pk E D delta s)
    (r0 : R) (gx : CoinXor R r0) (m0 : M)
    (A : CCA P M R C K W) {q h n : ℕ} (ha : bounded A q h n) :
    ∃ B : CPA P M R C K (Big M R W), passiveBounded B (2*q) (h+n) ∧
      explicitCCA pk E D A ≤ implicitCPA pk E B +
        16 * (q:ℝ)^2 * delta + 2 * Real.sqrt 2 * (n:ℝ) * s :=
  ⟨reduce r0 gx m0 E A, reduce_cost r0 gx m0 E A ha, security pk E D par r0 gx m0 A ha⟩

end FO
