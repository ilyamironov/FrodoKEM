import Selector.Base

/-!
# Hiding a random set of key labels from a weighted selector

Finite real coordinates can include separate real and imaginary components.
We work directly with reversible XOR oracles. Path.xorStep folds the
base lookup into the common gate and derives the rare event bound from
the single-label marginals, allowing shared tables and coherent controls.
The basis may include the output register and all purifying work registers. A terminal reward is constant on indices with the same output.

The path hypothesis describes each oracle call. No bound on the distance
or distinguishing probability after a sequence of calls is assumed.
-/

namespace GHS25.Selector.Hiding

noncomputable section

variable {K A : Type} [Fintype K] [Fintype A]

def sq (v : A → ℝ) : ℝ := ∑ i, v i ^ 2

def inner (x v : A → ℝ) : ℝ := ∑ i, x i * v i

def score (r v : A → ℝ) : ℝ := ∑ i, r i * v i ^ 2

/-- The same orthogonal gate acts in both executions and for every hidden label. -/
structure Gate (A : Type) [Fintype A] where
  run : (A → ℝ) → A → ℝ
  preserve : ∀ x y, inner (run x) (run y) = inner x y
  onto : Function.Surjective run

private theorem gate_sq (U : Gate A) (v : A → ℝ) : sq (U.run v) = sq v := by
  simpa only [sq, inner, pow_two] using U.preserve v v

private theorem gate_dist (U : Gate A) (y v : A → ℝ) :
    sq (U.run y - U.run v) = sq (y - v) := by
  have idn (x z : A → ℝ) : sq (x-z) = sq x - 2 * inner x z + sq z := by
    simp only [sq, inner, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [idn, idn, gate_sq, gate_sq, U.preserve]

private theorem gate_test (U : Gate A) (x y v : A → ℝ) :
    inner (U.run x) (U.run y - U.run v) = inner x (y - v) := by
  have idn (a b c : A → ℝ) : inner a (b-c) = inner a b - inner a c := by
    simp only [inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [idn, idn, U.preserve, U.preserve]

open scoped Classical

def moved (s : Equiv.Perm A) (i : A) : ℝ := if s i = i then 0 else 1

/-- Hidden label lists have law p. At each call a given basis coordinate
moves with probability at most rate under the relative oracle permutation.
No independence between calls is imposed. -/
inductive Path (p : K → ℝ) (rate : ℝ) :
    ℕ → (A → ℝ) → (K → A → ℝ) → Prop
  | start (v : A → ℝ) (hv : sq v = 1) : Path p rate 0 v (fun _ => v)
  | step {b v w} (before : Path p rate b v w) (U : Gate A) (s : K → Equiv.Perm A)
      (inv : ∀ k, Function.Involutive (s k))
      (rare : ∀ i, ∑ k, p k * moved (s k) i ≤ rate) :
      Path p rate (b+1) (U.run v) (fun k => U.run (w k ∘ s k))

omit [Fintype A] in
/-- Uniform single-label marginals suffice. Coordinates on the encryption
tag or inert branches have address none. -/
theorem rare_of_labels {Seed : Type} [Fintype Seed] [DecidableEq Seed]
    {p : K → ℝ} {U : Type} [Fintype U] {s : K → Equiv.Perm A}
    (labels : K → U → Seed) (addr : A → Option Seed)
    (hp : ∀ k, 0 ≤ p k)
    (uniform : ∀ j a, (∑ k, p k * (if labels k j = a then 1 else 0)) =
      1 / (Fintype.card Seed : ℝ))
    (support : ∀ k i, s k i ≠ i → ∃ j, addr i = some (labels k j)) :
    ∀ i, (∑ k, p k * moved (s k) i) ≤ (Fintype.card U : ℝ) / Fintype.card Seed := by
  intro i
  cases ha : addr i with
  | none =>
    have same (k : K) : s k i = i := by
      by_contra h
      obtain ⟨_,e⟩ := support k i h
      rw [ha] at e
      contradiction
    simp only [moved, same, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity
  | some a =>
    calc
      _ ≤ ∑ k, p k * ∑ j, if labels k j = a then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum ?_
        intro k _
        refine mul_le_mul_of_nonneg_left ?_ (hp k)
        by_cases h : s k i = i
        · simp only [moved, h, ↓reduceIte]
          exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
        obtain ⟨j,hj⟩ := support k i h
        have eq : labels k j = a := Option.some.inj (hj.symm.trans ha)
        calc
          _ = (if labels k j = a then (1:ℝ) else 0) := by simp [moved,h,eq]
          _ ≤ _ := Finset.single_le_sum
            (f := fun l => if labels k l = a then (1:ℝ) else 0)
            (fun l _ => by by_cases e : labels k l = a <;> simp [e]) (Finset.mem_univ j)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

section ControlledXOR

/-- Coherent enable bit, query address, XOR target, private workspace. The
address type may combine key and encryption tags. -/
abbrev Register (X Bits Aux : Type) := Bool × X × (Bits → Bool) × Aux

variable {X Bits Aux : Type} [Fintype X] [Fintype Bits] [DecidableEq Bits] [Fintype Aux]

/-- Controlled lookup on an arbitrary fixed-length bit string. -/
def lookup (T : X → Bits → Bool) (i : Register X Bits Aux) : Register X Bits Aux :=
  (i.1, i.2.1, (fun j => i.2.2.1 j ^^ (i.1 && T i.2.1 j)), i.2.2.2)

omit [Fintype X] [Fintype Bits] [DecidableEq Bits] [Fintype Aux] in
private theorem invol (T : X → Bits → Bool) :
    Function.Involutive (lookup (Aux := Aux) T) := by
  rintro ⟨c,x,y,a⟩
  simp only [lookup]
  congr 3
  funext j
  cases c <;> cases y j <;> cases T x j <;> rfl

omit [Fintype X] [Fintype Bits] [DecidableEq Bits] [Fintype Aux] in
private theorem relInvol (T F : X → Bits → Bool) :
    Function.Involutive (lookup (Aux := Aux) F ∘ lookup T) := by
  rintro ⟨c,x,y,a⟩
  simp only [lookup, Function.comp_apply]
  congr 3
  funext j
  cases c <;> cases y j <;> cases T x j <;> cases F x j <;> rfl

/-- Fold the base lookup into the same post-query gate on both paths. -/
def query (U : Gate (Register X Bits Aux)) (T : X → Bits → Bool) :
    Gate (Register X Bits Aux) where
  run := fun v => U.run (v ∘ lookup T)
  preserve := by
    intro v w
    rw [U.preserve]
    exact Equiv.sum_comp (Function.Involutive.toPerm _ (invol (Aux := Aux) T))
      (fun i => v i * w i)
  onto := by
    intro w
    obtain ⟨v,rfl⟩ := U.onto w
    refine ⟨v ∘ lookup T, ?_⟩
    exact congrArg U.run (funext fun i => congrArg v (invol T i))

/-- At a shared-oracle call, the address label need only be defined for key
queries. A change in either table is restricted to a hidden key address.
The bound on touched coordinates is proved from the marginals of those
labels. Both branches of a controlled call are covered. -/
theorem Path.xorStep {Seed User : Type} [Fintype Seed] [DecidableEq Seed] [Fintype User]
    {p : K → ℝ} {b : ℕ} {v : Register X Bits Aux → ℝ}
    {w : K → Register X Bits Aux → ℝ}
    (before : Path p ((Fintype.card User : ℝ) / Fintype.card Seed) b v w)
    (U : Gate (Register X Bits Aux)) (T : X → Bits → Bool) (F : K → X → Bits → Bool)
    (labels : K → User → Seed) (addr : X → Option Seed)
    (hp : ∀ k, 0 ≤ p k)
    (uniform : ∀ j a, (∑ k, p k * (if labels k j = a then 1 else 0)) =
      1 / (Fintype.card Seed : ℝ))
    (support : ∀ k x, F k x ≠ T x → ∃ j, addr x = some (labels k j)) :
    Path p ((Fintype.card User : ℝ) / Fintype.card Seed) (b+1)
      ((query U T).run v) (fun k => (query U (F k)).run (w k)) := by
  let s (k : K) : Equiv.Perm (Register X Bits Aux) :=
    Function.Involutive.toPerm _ (relInvol T (F k))
  have inv (k : K) : Function.Involutive (s k) := relInvol T (F k)
  have hit : ∀ k i, s k i ≠ i → ∃ j, addr i.2.1 = some (labels k j) := by
    intro k i hi
    apply support
    intro eq
    apply hi
    change lookup (F k) (lookup T i) = i
    have hh : lookup (F k) (lookup T i) = lookup T (lookup T i) := by
      simp only [lookup, eq]
    exact hh.trans (invol T i)
  have rare := rare_of_labels labels (fun i : Register X Bits Aux => addr i.2.1)
    hp uniform hit
  have step := Path.step before (query U T) s inv rare
  have agree (k : K) :
      (query U T).run (w k ∘ s k) = (query U (F k)).run (w k) := by
    apply congrArg U.run
    funext i
    change w k (lookup (F k) (lookup T (lookup T i))) = w k (lookup (F k) i)
    rw [invol T i]
  simp only [agree] at step
  exact step

/-- A query circuit, with one fixed gate after each coherent lookup.
The list is in reverse execution order. The initial vector can include
arbitrary preparation independent of the hidden key labels. -/
def runXor (T : X → Bits → Bool) (v : Register X Bits Aux → ℝ) :
    List (Gate (Register X Bits Aux)) → Register X Bits Aux → ℝ
  | [] => v
  | U :: us => (query U T).run (runXor T v us)

/-- Compile a circuit of explicit tagged XOR lookups into a hiding path.
The encryption tag is unchanged. Only the key tag may be reprogrammed. -/
theorem tagged_path {Seed Enc User : Type} [Fintype Seed] [DecidableEq Seed]
    [Fintype User] [Fintype Enc] {p : K → ℝ}
    (G : List (Gate (Register (Seed ⊕ Enc) Bits Aux)))
    (v : Register (Seed ⊕ Enc) Bits Aux → ℝ) (hv : sq v = 1)
    (E : Enc → Bits → Bool) (T : Seed → Bits → Bool) (F : K → Seed → Bits → Bool)
    (labels : K → User → Seed) (hp : ∀ k, 0 ≤ p k)
    (uniform : ∀ j a, (∑ k, p k * (if labels k j = a then 1 else 0)) =
      1 / (Fintype.card Seed : ℝ))
    (support : ∀ k x, F k x ≠ T x → ∃ j, labels k j = x) :
    Path p ((Fintype.card User : ℝ) / Fintype.card Seed) G.length
      (runXor (Sum.elim T E) v G) (fun k => runXor (Sum.elim (F k) E) v G) := by
  induction G with
  | nil => exact .start _ hv
  | cons g gs ih =>
    refine ih.xorStep g (Sum.elim T E) (fun k => Sum.elim (F k) E) labels
      (Sum.elim some (fun _ => none)) hp uniform ?_
    intro k x changed
    cases x with
    | inr _ => exact False.elim (changed rfl)
    | inl a =>
      obtain ⟨j,hj⟩ := support k a changed
      exact ⟨j, congrArg some hj.symm⟩

end ControlledXOR

private def energy (p : K → ℝ) (f : K → A → ℝ) : ℝ :=
  ∑ k, p k * sq (f k)

private def pair (p : K → ℝ) (f g : K → A → ℝ) : ℝ :=
  ∑ k, p k * inner (f k) (g k)

private def kick (s : K → Equiv.Perm A) (v : A → ℝ) : K → A → ℝ :=
  fun k i => v i - v (s k i)

private theorem cross {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    {f g : K → A → ℝ} {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hf : energy p f ≤ X^2) (hg : energy p g ≤ Y^2) : |pair p f g| ≤ X*Y := by
  let wt (a : K → A → ℝ) (j : K × A) := Real.sqrt (p j.1) * a j.1 j.2
  have es (a : K → A → ℝ) : (∑ j, wt a j ^ 2) = energy p a := by
    simp only [wt, Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (hp _), energy, sq,
      Finset.mul_sum]
  have ps : (∑ j, wt f j * wt g j) = pair p f g := by
    simp only [wt, Fintype.sum_prod_type, pair, inner, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (hp k)]
  have C := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (wt f) (wt g)
  rw [ps, es, es] at C
  have h0 : 0 ≤ energy p g := by
    rw [← es]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg (mul_nonneg hx hy), ← sq_le_sq, mul_pow]
  exact C.trans (mul_le_mul hf hg h0 (sq_nonneg _))

private theorem kick_energy {p : K → ℝ} {rate : ℝ} {s : K → Equiv.Perm A}
    (hp : ∀ k, 0 ≤ p k)
    (rare : ∀ i, ∑ k, p k * moved (s k) i ≤ rate)
    (hl : 0 ≤ rate) (x : A → ℝ) (hx : sq x ≤ 1) :
    energy p (kick s x) ≤ (2 * Real.sqrt rate)^2 := by
  have single (k : K) : sq (kick s x k) ≤ 4 * ∑ i, moved (s k) i * x i ^ 2 := by
    let f (i : A) := moved (s k) i * x i ^ 2
    calc
      _ ≤ ∑ i, (2 * f i + 2 * f (s k i)) := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases h : s k i = i
        · simp [kick, f, moved, h]
        · have h' : s k (s k i) ≠ s k i := fun e => h ((s k).injective e)
          simp only [kick, f, moved, h, h', ↓reduceIte, one_mul]
          nlinarith [sq_nonneg (x i + x (s k i))]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp (s k) f]
        unfold f
        ring
  calc
    _ ≤ ∑ k, p k * (4 * ∑ i, moved (s k) i * x i ^ 2) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (single k) (hp k)
    _ = 4 * ∑ i, (∑ k, p k * moved (s k) i) * x i ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * ∑ i, rate * x i ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rare i) (sq_nonneg _))
      (by norm_num)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hl, show (2:ℝ)^2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl hx) (by norm_num)

private theorem square_identity {s : Equiv.Perm A} (hs : Function.Involutive s)
    (v w : A → ℝ) :
    sq (w ∘ s - v) = sq (w-v) + sq (fun i => v i - v (s i)) +
      2 * inner (fun i => v i - v (s i)) (w-v) := by
  unfold sq inner
  rw [← Equiv.sum_comp s (fun i => ((w ∘ s - v) i)^2)]
  simp only [Pi.sub_apply, Function.comp_apply, hs _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem signed_identity {s : Equiv.Perm A} (hs : Function.Involutive s)
    (x v w : A → ℝ) :
    inner x (w ∘ s - v) = inner x (w-v) - inner (fun i => x i - x (s i)) (w-v) -
      (1/2) * inner (fun i => x i - x (s i)) (fun i => v i - v (s i)) := by
  have sym (f : A → ℝ) : ∑ i, f i = ∑ i, (1/2) * (f i + f (s i)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp s f]
    ring
  simp only [inner, Pi.sub_apply, Function.comp_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Eq.trans (sym _)
  refine Eq.trans ?_ (sym _).symm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hs i]
  ring

private structure Moments (p : K → ℝ) (rate : ℝ) (b : ℕ) (v : A → ℝ)
    (w : K → A → ℝ) : Prop where
  base : sq v = 1
  alt : ∀ k, sq (w k) = 1
  second : energy p (fun k => w k - v) ≤ (2 * (b:ℝ) * Real.sqrt rate)^2
  first : ∀ x, sq x ≤ 1 →
    |pair p (fun _ => x) (fun k => w k - v)| ≤ 2 * (b:ℝ)^2 * rate

private theorem moments {p : K → ℝ} {rate : ℝ} {b : ℕ}
    {v : A → ℝ} {w : K → A → ℝ} (hp : ∀ k, 0 ≤ p k) (hl : 0 ≤ rate)
    (path : Path p rate b v w) : Moments p rate b v w := by
  induction path with
  | start v hv =>
    constructor
    · exact hv
    · exact fun _ => hv
    · simp [energy, sq]
    · intro x _
      simp [pair, inner]
  | @step b v w prior U s inv rare ih =>
    have vK := kick_energy hp rare hl v (le_of_eq ih.base)
    constructor
    · rw [gate_sq, ih.base]
    · intro k
      rw [gate_sq, ← ih.alt k]
      unfold sq
      exact Equiv.sum_comp (s k) (fun i => (w k i)^2)
    · have eqn : energy p (fun k => U.run (w k ∘ s k) - U.run v) =
          energy p (fun k => w k-v) + energy p (kick s v) +
          2 * pair p (kick s v) (fun k => w k-v) := by
        simp only [energy, pair, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [gate_dist, square_identity (inv k)]
        unfold kick
        ring
      rw [eqn]
      have step := (abs_le.mp (cross hp (by positivity) (by positivity) vK ih.second)).2
      have bound := add_le_add (add_le_add ih.second vK) (mul_le_mul_of_nonneg_left step
        (show (0:ℝ) ≤ 2 by norm_num))
      push_cast
      exact bound.trans (by apply le_of_eq; ring)
    · intro x hx
      obtain ⟨y,rfl⟩ := U.onto x
      rw [gate_sq] at hx
      have yK := kick_energy hp rare hl y hx
      have eqn : pair p (fun _ => U.run y) (fun k => U.run (w k ∘ s k) - U.run v) =
          pair p (fun _ => y) (fun k => w k-v) - pair p (kick s y) (fun k => w k-v) -
          (1/2)*pair p (kick s y) (kick s v) := by
        simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [gate_test, signed_identity (inv k)]
        unfold kick
        ring
      rw [eqn]
      have h1 := abs_le.mp (ih.first y hx)
      have h2 := abs_le.mp (cross hp (by positivity) (by positivity) yK ih.second)
      have h3 := abs_le.mp (cross hp (by positivity) (by positivity) yK vK)
      have hs1 : 2 * Real.sqrt rate * (2 * (b : ℝ) * Real.sqrt rate) = 4 * b * rate := by
        calc
          _ = 4 * b * Real.sqrt rate ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hl]
      have hs2 : 2 * Real.sqrt rate * (2 * Real.sqrt rate) = 4 * rate := by
        rw [← pow_two, mul_pow, Real.sq_sqrt hl]
        ring
      rw [hs1] at h2
      rw [hs2] at h3
      push_cast
      rw [abs_le]
      constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

private theorem centered {m : ℝ} {r v : A → ℝ} (hm : 0 < m)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ m) (hv : sq v = 1) :
    ∃ x : A → ℝ, sq x ≤ 1 ∧ ∀ w, sq w = 1 →
      |score r w - score r v - m * inner x (w-v)| ≤ (m/2) * sq (w-v) := by
  let x (i : A) := (2*r i - m) / m * v i
  have mul_x (i : A) : m * x i = (2*r i - m) * v i := by
    unfold x
    field_simp
  refine ⟨x, ?_, ?_⟩
  · apply le_trans _ hv.le
    unfold sq
    refine Finset.sum_le_sum ?_
    intro i _
    apply sq_le_sq.mpr
    apply le_of_mul_le_mul_left _ hm
    rw [← abs_of_pos hm, ← abs_mul, mul_x, abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hr i]))
      (abs_nonneg _)
  · intro w hw
    have ident : score r w - score r v - m * inner x (w-v) =
        (∑ i, (r i - m/2) * (w i-v i)^2) + m/2 * (sq w - sq v) := by
      simp only [score, inner, sq, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← mul_assoc m, mul_x]
      ring
    rw [ident, hw, hv, sub_self, mul_zero, add_zero]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [sq, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (w i-v i)), Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hr i]))
      (sq_nonneg _)

/-- The score of a selector with nonnegative reward at most m changes by at
most 4m b² rate on replacing a shared key table by independent tapes. Here
rate bounds the probability that a fixed coordinate moves. The
absolute value is taken after averaging the hidden labels. -/
theorem weighted_hiding {p : K → ℝ} {rate m : ℝ} {b : ℕ} {v : A → ℝ}
    {w : K → A → ℝ} {r : A → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (hl : 0 ≤ rate) (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ m)
    (path : Path p rate b v w) :
    |(∑ k, p k * score r (w k)) - score r v| ≤ 4 * m * (b : ℝ)^2 * rate := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have hz : ∀ i, r i = 0 := fun i => le_antisymm (hr i).2 (hr i).1
    simp [score, hz]
  have mom := moments hp hl path
  obtain ⟨x,hx,c⟩ := centered h hr mom.base
  have residual : |(∑ k, p k * score r (w k)) - score r v -
      m * pair p (fun _ => x) (fun k => w k - v)| ≤ (m/2) * energy p (fun k => w k-v) := by
    have ident : (∑ k, p k * score r (w k)) - score r v -
        m * pair p (fun _ => x) (fun k => w k - v) =
        ∑ k, p k * (score r (w k) - score r v - m * inner x (w k - v)) := by
      have aux : score r v = ∑ k, p k * score r v := by
        rw [← Finset.sum_mul, hp1, one_mul]
      conv_lhs => rw [aux]
      simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ident]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    rw [energy, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k _
    rw [abs_mul, abs_of_nonneg (hp k), mul_left_comm (m/2)]
    exact mul_le_mul_of_nonneg_left (c _ (mom.alt k)) (hp k)
  have h2 := residual.trans (mul_le_mul_of_nonneg_left mom.second (by positivity))
  rw [mul_pow, Real.sq_sqrt hl] at h2
  have h1 := mul_le_mul_of_nonneg_left (mom.first x hx) hm
  rw [← abs_of_nonneg hm, ← abs_mul, abs_of_nonneg hm] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end

end GHS25.Selector.Hiding
