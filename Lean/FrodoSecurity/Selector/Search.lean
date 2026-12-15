import Selector.Base

/-!
# Query-weighted failure search

This module works at the level of unnormalised branch amplitudes. A `Run` records
only one-step constraints. Its trace contains the address norms at public reads
in the masked, public reference process. In particular it need not reveal any
secret-dependent failure test. The QROM implementation has to supply these
local constraints. The recursion, the choice of a uniformly random read,
and averaging over arbitrary correlated tapes are proved here.
-/

namespace GHS25.Selector.Search
noncomputable section
open Finset
set_option maxHeartbeats 500000

variable {I X : Type} [Fintype I] [Fintype X]

/-- Euclidean norm of an array of branch amplitudes. -/
def l2 (a : I → ℝ) : ℝ := √(∑ i, a i ^ 2)

theorem l2_add (a b : I → ℝ) :
    l2 (fun i => a i + b i) ≤ l2 a + l2 b := by
  unfold l2
  apply (Real.sqrt_le_left (by positivity)).mpr
  have expand : ∑ i, (a i + b i)^2 =
      (∑ i, a i^2) + 2 * (∑ i, a i * b i) + (∑ i, b i^2) := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  rw [expand, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [Real.sum_mul_le_sqrt_mul_sqrt univ a b]

theorem l2_le {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    l2 a ≤ l2 b :=
  Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (hab i) 2)

theorem l2_scale (a : I → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    l2 (fun i => k * a i) = k * l2 a := by
  simp only [l2, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

theorem l2_root (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    l2 (fun i => √(a i)) = √(∑ i, a i) := by
  simp only [l2, fun i => Real.sq_sqrt (ha i)]

/-- The charge from address x uses the square of the norm at x. -/
def atRead (a β : X → ℝ) : ℝ := ∑ x, a x ^ 2 * β x

theorem atRead_nonneg (a : X → ℝ) {β : X → ℝ} (h : ∀ x, 0 ≤ β x) :
    0 ≤ atRead a β := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (h x)

/-- Orthogonal blocks allow a different compression bound at each address. -/
theorem read_growth (a before after β : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ β x) (hpost : ∀ x, 0 ≤ after x)
    (step : ∀ x, after x ≤ before x + 2 * √(2 * β x) * a x) :
    l2 after ≤ l2 before + 2 * √(2 * atRead a β) := by
  have factor (x : X) : 2 * √(2 * β x) * a x = 2 * √2 * √(a x ^ 2 * β x) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha _)]
    ring
  simp only [factor] at step
  apply (l2_le hpost step).trans
  apply (l2_add _ _).trans_eq
  rw [l2_scale _ (by positivity), l2_root _ (fun x => mul_nonneg (sq_nonneg _) (hb x)),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), atRead]
  ring

/-- Cost of one read and all subsequent reads on the same path. -/
theorem read_budget {b r : ℝ} (g : ℕ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    2 * √(2 * b) + 2 * √(2 * g * r) ≤ 2 * √(2 * (g + 1 : ℝ) * (b + r)) := by
  have h : 0 ≤ (√(2 * b) * √(g : ℝ) - √(2 * r)) ^ 2 := sq_nonneg _
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)] at h
  have h' : √(2 * g * r) = √(g : ℝ) * √(2 * r) := by
    rw [show 2 * (g:ℝ) * r = g * (2 * r) by ring, Real.sqrt_mul (by positivity)]
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (g + 1 : ℝ) * (b + r) by positivity)
  have hsq' := Real.sq_sqrt (show 0 ≤ 2 * (g:ℝ) * r by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ 2 * b by positivity)
  rw [h'] at hsq' ⊢
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h, hsq, hsq', h2]

/-- A public read records its address norms. A fork groups observed outcomes,
challenge answers or reference extraction outcomes. All amplitudes already
include the probability of reaching the node. -/
inductive Trace (X : Type) where
  | done
  | read (a : X → ℝ) (tail : Trace X)
  | fork {n : ℕ} (next : Fin n → Trace X)

/-- Reference address probability at index j (starting at zero). No event
past the end of a branch. No measurement in an earlier slot. -/
def address : Trace X → ℕ → X → ℝ
  | .done, _, _ => 0
  | .read a _, 0, x => a x ^ 2
  | .read _ t, j+1, x => address t j x
  | .fork next, j, x => ∑ i, address (next i) j x

/-- The selector can abstain. A zero cap gives zero mass. -/
def selected (t : Trace X) (g : ℕ) (x : X) : ℝ :=
  (∑ j ∈ range g, address t j x) / g

def score (t : Trace X) (g : ℕ) (β : X → ℝ) : ℝ :=
  ∑ x, selected t g x * β x

/-- Sum of weighted address probabilities across reads of a reference tree. -/
def cost (β : X → ℝ) : Trace X → ℝ
  | .done => 0
  | .read a t => atRead a β + cost β t
  | .fork next => ∑ i, cost β (next i)

theorem cost_nonneg {β : X → ℝ} (hb : ∀ x, 0 ≤ β x) (t : Trace X) : 0 ≤ cost β t := by
  induction t with
  | done => exact le_rfl
  | read a t ih => exact add_nonneg (atRead_nonneg a hb) ih
  | fork _ ih => exact sum_nonneg fun i _ => ih i

/-- Amplitudes at a node: success in the actual process, distance between
actual and reference, reference mark, reference norm. -/
structure Frame where
  hit : ℝ
  gap : ℝ
  mark : ℝ
  norm : ℝ
  hit_nn : 0 ≤ hit
  gap_nn : 0 ≤ gap
  mark_nn : 0 ≤ mark
  norm_nn : 0 ≤ norm

/-- One local observation or extraction. The transfer implication is
needed only with respect to the specified child. A stopped branch may
discharge it by its mark regardless of what the public reference does next. -/
structure Split {n : ℕ} (s : Frame) (v : Fin n → Frame) (D : ℝ) where
  actual : Fin n → ℝ
  fee : Fin n → ℝ
  nn : ∀ i, 0 ≤ actual i
  mass : s.hit = l2 actual
  localCost : l2 fee ≤ s.gap + D * s.norm
  mark : l2 (fun i => (v i).mark) ≤ s.mark
  norm : l2 (fun i => (v i).norm) ≤ s.norm
  transfer : ∀ i c, (v i).mark ≤ c → (v i).hit ≤ (v i).gap + c → actual i ≤ fee i + c

/-- Local run semantics. Reference norm and distance are preserved by public
reads. A fork spends k decapsulations, typically zero (observation or
challenge) or one (extraction). Gates preserving the frame are implicit. -/
inductive Run (β : X → ℝ) (D : ℝ) : Trace X → ℕ → ℕ → Frame → Prop
  | done {g d s} (stop : s.hit = 0) : Run β D .done g d s
  | read {a t g d s v} (before after : X → ℝ)
      (tail : Run β D t g d v)
      (nn : ∀ x, 0 ≤ a x) (full : l2 a ≤ s.norm) (nn' : ∀ x, 0 ≤ after x)
      (pre : l2 before = s.mark) (post : l2 after = v.mark)
      (step : ∀ x, after x ≤ before x + 2 * √(2 * β x) * a x)
      (hit : s.hit = v.hit) (gap : v.gap ≤ s.gap) (norm : v.norm ≤ s.norm) :
      Run β D (.read a t) (g + 1) d s
  | fork {n g d s} {k : ℕ} {next : Fin n → Trace X} {v : Fin n → Frame}
      (split : Split s v (k * D)) (child : ∀ i, Run β D (next i) g d (v i)) :
      Run β D (.fork next) g (d + k) s

variable {β : X → ℝ} {D : ℝ} {t : Trace X} {g d : ℕ} {s : Frame}

omit [Fintype X] in
theorem selected_nonneg (t : Trace X) (g : ℕ) (x : X) : 0 ≤ selected t g x := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro j hj
  clear hj
  induction t generalizing j with
  | done => exact le_rfl
  | read a _ ih =>
    cases j with
    | zero => exact sq_nonneg _
    | succ k => exact ih k
  | fork _ ih => exact sum_nonneg fun i _ => ih i j

theorem Run.mass (r : Run β D t g d s) (j : ℕ) : ∑ x, address t j x ≤ s.norm ^ 2 := by
  induction r generalizing j with
  | @done _ _ s _ => simpa [address] using sq_nonneg s.norm
  | @read a t g d s v _ _ _ _ full _ _ _ _ _ _ norm ih =>
    cases j with
    | zero =>
      change ∑ x, a x ^ 2 ≤ s.norm ^ 2
      exact (Real.sqrt_le_left s.norm_nn).mp full
    | succ j => exact (ih j).trans (pow_le_pow_left₀ v.norm_nn norm 2)
  | @fork n g d s k next v split _ ih =>
    simp only [address]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => ih i j).trans ((Real.sqrt_le_left s.norm_nn).mp split.norm)

theorem Run.subprobability (r : Run β D t g d s) (unit : s.norm = 1) :
    ∑ x, selected t g x ≤ 1 := by
  simp only [selected, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have b : ∑ j ∈ range g, ∑ x, address t j x ≤ (g : ℝ) := by
    simpa [unit] using (sum_le_sum (s := range g) (fun i _ => r.mass i))
  by_cases h : g = 0
  · simp [h]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < g)).mpr (by simpa using b)

theorem Run.cost_slots (r : Run β D t g d s) :
    cost β t = ∑ j ∈ range g, ∑ x, address t j x * β x := by
  induction r with
  | done => simp [cost, address]
  | read _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [sum_range_succ',add_comm]
    simp only [cost, address, ih, atRead]
  | @fork n g d s k next v split _ ih =>
    simp only [cost, ih, address, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_comm

/-- Measuring a uniform public query gives exactly the search budget divided
by the query cap. The identity covers missing queries and the zero-query case. -/
theorem Run.cost_eq (r : Run β D t g d s) : cost β t = g * score t g β := by
  rw [r.cost_slots]
  by_cases h : g = 0
  · simp [h]
  rw [sum_comm]
  unfold score selected
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (g:ℝ) ≠ 0)]

theorem score_nonneg (t : Trace X) (g : ℕ) (h : ∀ x, 0 ≤ β x) : 0 ≤ score t g β :=
  sum_nonneg fun x _ => mul_nonneg (selected_nonneg t g x) (h x)

/-- Search potential. The remaining query count and the sum of the reference
charges are both local to this subtree. Outside this theorem only the initial
state is required to have norm one. -/
theorem search (r : Run β D t g d s) (hβ : ∀ x, 0 ≤ β x) (hD : 0 ≤ D) :
    s.hit ≤ s.gap + (s.mark + 2 * √(2 * g * cost β t) + d * D * s.norm) := by
  induction r with
  | @done g d s stop =>
    rw [stop]
    exact add_nonneg s.gap_nn (add_nonneg (add_nonneg s.mark_nn (by positivity))
      (mul_nonneg (by positivity) s.norm_nn))
  | @read a t g d s v before after tail ha _ hpost pre post step hit gap norm ih =>
    have growth := read_growth a before after β ha hβ hpost step
    rw [pre, post] at growth
    rw [hit, cost, Nat.cast_succ]
    have book := read_budget g (atRead_nonneg a hβ) (cost_nonneg hβ t)
    linarith only [ih, gap, growth, book, mul_le_mul_of_nonneg_left norm
      (show 0 ≤ d * D by positivity)]
  | @fork n g d s k next v split _ ih =>
    let M := fun i => (v i).mark
    let R := fun i => 2 * √(2 * g * cost β (next i))
    let N := fun i => d * D * (v i).norm
    have each (i) : split.actual i ≤ split.fee i + (M i + R i + N i) := by
      apply split.transfer i _ _ (ih i)
      exact (le_add_of_nonneg_right (show 0 ≤ R i by unfold R; positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (v i).norm_nn))
    have charge : l2 R = 2 * √(2 * g * cost β (.fork next)) := by
      unfold R
      rw [l2_scale _ (by norm_num), l2_root _ (fun i =>
        mul_nonneg (by positivity) (cost_nonneg hβ (next i))), ← mul_sum, cost]
    have drift : l2 N ≤ d * D * s.norm := by
      unfold N
      rw [l2_scale _ (by positivity)]
      exact mul_le_mul_of_nonneg_left split.norm (by positivity)
    rw [split.mass, Nat.cast_add]
    apply (l2_le split.nn each).trans
    apply (l2_add split.fee _).trans
    have first := (l2_add M R).trans (add_le_add split.mark charge.le)
    have second := (l2_add (fun i => M i + R i) N).trans (add_le_add first drift)
    apply (add_le_add split.localCost second).trans_eq
    ring

/-- Clean, equal initial states. -/
def Clean (s : Frame) : Prop := s.gap = 0 ∧ s.mark = 0 ∧ s.norm = 1

theorem search_uniform (r : Run β D t g d s) (hβ : ∀ x, 0 ≤ β x) (hD : 0 ≤ D)
    (clean : Clean s) :
    s.hit ≤ 2 * g * √(2 * score t g β) + d * D := by
  have h := search r hβ hD
  have eq : 2 * (g : ℝ) * (g * score t g β) = (g : ℝ)^2 * (2 * score t g β) := by ring
  rw [clean.1, clean.2.1, clean.2.2, r.cost_eq, eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), zero_add, zero_add, mul_one, ← mul_assoc] at h
  exact h

/-- Root mean square of the square root of a nonnegative observable. -/
theorem l2_weight (μ y : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hy : ∀ i, 0 ≤ y i) :
    l2 (fun i => √(μ i) * √(y i)) = √(∑ i, μ i * y i) := by
  simp only [l2, mul_pow, fun i => Real.sq_sqrt (hμ i), fun i => Real.sq_sqrt (hy i)]

/-- Averaging requires no independence between the selected failure rate
and the maximum salt occupancy. -/
theorem weighted_mean (μ y T f : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (hy : ∀ i, 0 ≤ y i) (hT : ∀ i, 0 ≤ T i) (hf : ∀ i, 0 ≤ f i)
    {δ τ A B : ℝ} (mean : ∑ i, μ i * y i ≤ δ) (salt : ∑ i, μ i * T i ≤ τ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (per : ∀ i, f i ≤ A * √(y i) + B * (1 + √(T i))) :
    ∑ i, μ i * f i ^ 2 ≤ (A * √δ + B * (1 + √τ))^2 := by
  let w := fun i => √(μ i)
  let u := fun i => w i * √(y i)
  let v := fun i => w i * √(T i)
  have each (i) : w i * f i ≤ A * u i + B * (w i + v i) := by
    apply (mul_le_mul_of_nonneg_left (per i) (Real.sqrt_nonneg (μ i))).trans_eq
    unfold u v w
    ring
  have hw : l2 w = 1 := by
    rw [show l2 w = _ from l2_root μ hμ, total, Real.sqrt_one]
  have hu : l2 u ≤ √δ := (l2_weight μ y hμ hy).trans_le (Real.sqrt_le_sqrt mean)
  have hv : l2 v ≤ √τ := (l2_weight μ T hμ hT).trans_le (Real.sqrt_le_sqrt salt)
  have bound : l2 (fun i => w i * f i) ≤ A * √δ + B * (1 + √τ) := by
    apply (l2_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (hf i)) each).trans
    apply (l2_add _ _).trans
    rw [l2_scale _ hA, l2_scale _ hB]
    exact add_le_add (mul_le_mul_of_nonneg_left hu hA) (mul_le_mul_of_nonneg_left
      ((l2_add w v).trans (add_le_add hw.le hv)) hB)
  simp only [l2, w, mul_pow, fun i => Real.sq_sqrt (hμ i)] at bound
  exact (Real.sqrt_le_left (by positivity)).mp bound

/-- Average success over keys, tapes and the hidden bit. The only rate input
is the actual score of the public selector. -/
theorem failure_mean (μ : I → ℝ) (g d : ℕ) (ε τ δ : ℝ)
    (T : I → ℝ) (β : I → X → ℝ) (t : I → Trace X) (s : I → Frame)
    (hμ : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1) (_hε : 0 ≤ ε)
    (hT : ∀ i, 0 ≤ T i) (hβ : ∀ i x, 0 ≤ β i x)
    (runs : ∀ i, Run (β i) (2 * (1 + √(T i)) * √ε) (t i) g d (s i))
    (start : ∀ i, Clean (s i))
    (mean : ∑ i, μ i * score (t i) g (β i) ≤ δ)
    (salt : ∑ i, μ i * T i ≤ τ) :
    ∑ i, μ i * (s i).hit ^ 2 ≤ (2 * g * √(2 * δ) + 2 * d * (1 + √τ) * √ε)^2 := by
  let A := 2 * (g : ℝ) * √2
  let B := 2 * (d : ℝ) * √ε
  have per (i) : (s i).hit ≤ A * √(score (t i) g (β i)) + B * (1 + √(T i)) := by
    apply (search_uniform (runs i) (hβ i) (by positivity) (start i)).trans_eq
    unfold A B
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  apply (weighted_mean μ _ T _ hμ total (fun i => score_nonneg _ _ (hβ i)) hT
    (fun i => (s i).hit_nn) mean salt (show 0 ≤ A by unfold A; positivity)
    (show 0 ≤ B by unfold B; positivity) per).trans_eq
  unfold A B
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- A measurement, including a challenge draw, creates no extraction fee. -/
def Split.observation {n : ℕ} {v : Fin n → Frame}
    (mass : s.hit = l2 (fun i => (v i).hit))
    (dist : l2 (fun i => (v i).gap) ≤ s.gap)
    (mark : l2 (fun i => (v i).mark) ≤ s.mark)
    (norm : l2 (fun i => (v i).norm) ≤ s.norm) : Split s v 0 where
  actual i := (v i).hit
  fee i := (v i).gap
  nn i := (v i).hit_nn
  mass := mass
  localCost := by simpa using dist
  mark := mark
  norm := norm
  transfer _ _ _ h := h

/-- Local extraction. u and w are actual and reference inputs passed through
the unmasked extraction. v is the child after masked extraction. The arrays
dist, ref, diff stand for the norms of u-w, w, and w-v respectively.
The first disjunct uses the local verification test. In the second, a
wrong extraction stops the actual solver, but the reference continues.
Only the current mark is spent on that branch. -/
def Split.extraction {n : ℕ} {v : Fin n → Frame} (ε T : ℝ)
    (actual dist ref diff : Fin n → ℝ) (nn : ∀ i, 0 ≤ actual i)
    (mass : s.hit = l2 actual) (hDist : l2 dist ≤ s.gap) (hRef : l2 ref ≤ s.norm)
    (hDiff : l2 diff ≤ 2 * √T * √ε * s.norm)
    (hMark : l2 (fun i => (v i).mark) ≤ s.mark)
    (hNorm : l2 (fun i => (v i).norm) ≤ s.norm)
    (audit : ∀ i,
      (∀ c, 0 ≤ c → (v i).hit ≤ (v i).gap + c →
        actual i ≤ dist i + 2 * √ε * ref i + diff i + c) ∨
      (actual i ≤ dist i + diff i + (v i).norm ∧ (v i).mark = (v i).norm))
    (refNN : ∀ i, 0 ≤ ref i) : Split s v (2 * (1 + √T) * √ε) where
  actual := actual
  fee i := dist i + 2 * √ε * ref i + diff i
  nn := nn
  mass := mass
  mark := hMark
  norm := hNorm
  localCost := by
    apply (l2_add _ diff).trans
    have h : l2 (fun i => 2 * √ε * ref i) ≤ 2 * √ε * s.norm := by
      rw [l2_scale _ (by positivity)]
      exact mul_le_mul_of_nonneg_left hRef (by positivity)
    apply (add_le_add ((l2_add _ _).trans (add_le_add hDist h)) hDiff).trans_eq
    ring
  transfer := by
    intro i c hmark h
    rcases audit i with cont | ⟨stop, wrong⟩
    · exact cont c ((v i).mark_nn.trans hmark) h
    · have hn := mul_nonneg (show 0 ≤ 2 * √ε by positivity) (refNN i)
      linarith only [stop, wrong, hmark, hn]

section Owner

variable {U : Type} [Fintype U]
open scoped Classical

/-- Unknown and duplicated public keys can be sent to none. -/
def userMass (t : Trace X) (g : ℕ) (owner : X → Option U) (i : U) : ℝ :=
  ∑ x, if owner x = some i then selected t g x else 0

omit [Fintype U] in
theorem userMass_nonneg (t : Trace X) (g : ℕ) (owner : X → Option U) (i : U) :
    0 ≤ userMass t g owner i :=
  sum_nonneg fun x _ => by split <;> first | exact selected_nonneg _ _ _ | exact le_rfl

omit [Fintype U] in
def rate (owner : X → Option U) (p : U → ℝ) (x : X) : ℝ :=
  ((owner x).map p).getD 0

omit [Fintype U] [Fintype X] in
theorem rate_nonneg (owner : X → Option U) (p : U → ℝ) (hp : ∀ i, 0 ≤ p i) (x : X) :
    0 ≤ rate owner p x := by
  cases h : owner x with
  | none => simp [rate, h]
  | some i => simpa [rate, h] using hp i

/-- The exact selection reward, expressed using probabilities per user. -/
theorem score_owner (t : Trace X) (g : ℕ) (owner : X → Option U) (p : U → ℝ) :
    score t g (rate owner p) = ∑ i, userMass t g owner i * p i := by
  simp only [score, userMass, sum_mul]
  rw [sum_comm (γ := U)]
  apply sum_congr rfl
  intro x _
  cases h : owner x with
  | none => simp [rate, h]
  | some i => simp [rate, h]

theorem Run.user_subprobability (r : Run β D t g d s) (unit : s.norm = 1)
    (owner : X → Option U) : ∑ i, userMass t g owner i ≤ 1 := by
  apply le_trans _ (r.subprobability unit)
  simp only [userMass]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  cases h : owner x with
  | none => simpa using (selected_nonneg t g x)
  | some i => simp

end Owner

end
end GHS25.Selector.Search
