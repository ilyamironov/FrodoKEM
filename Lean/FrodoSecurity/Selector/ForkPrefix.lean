import Selector.Budget
import Selector.Seed
import SecurityProofs.GHSFrodo.Mixed
import SecurityProofs.Quantum.RewindRotation

/-!
# Weighted measurement of the fork's complex prefix circuit

The growth of the law on any subset of users is bounded by a single
binary measurement. Take the subset of users whose mass increases after
averaging over the planted labels. Since the weights lie in [0,m], this
event controls the weighted gain with factor m. The decreasing subset
controls its negative. No step multiplies by the number of outcomes.
-/
namespace GHS25.Selector.Budget
open Multiplex
open Frodo.Security
open Frodo.Security.GHSFrodo
open Frodo.Security.RewindAmplify
open Finset
open scoped Classical
noncomputable section

variable {K R V H User S : Type} [Fintype H] [Fintype User]

/-- Probability of reporting user i after fixing the two tagged tables. -/
def outcome (U : Table K R V → Unitary H) (init : H) (output : H → Option User)
    (E : R → V) (T : K → V) (i : User) : ℝ :=
  QROM.acceptMass (univ.filter fun a => output a = some i) (prepared (U (join E T)) init)

/-- The value of the empty outcome is zero. The circuit need not know p. -/
def score (U : Table K R V → Unitary H) (init : H) (output : H → Option User)
    (E : R → V) (p : User → ℝ) (T : K → V) : ℝ :=
  ∑ i, outcome U init output E T i * p i

private def event (output : H → Option User) (B : Finset User) : Finset H :=
  univ.filter (fun a => ∃ i ∈ B, output a = some i)

omit [Fintype User] in
private theorem event_identity (U : Table K R V → Unitary H) (init : H)
    (output : H → Option User) (E : R → V) (T : K → V) (B : Finset User) :
    ∑ i ∈ B, outcome U init output E T i =
      QROM.acceptMass (event output B) (prepared (U (join E T)) init) := by
  simp only [outcome, event, QROM.acceptMass, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  cases h : output a with
  | none => simp
  | some i =>
    by_cases hi : i ∈ B <;> simp [hi]

theorem outcome_valid (U : Table K R V → Unitary H) (init : H)
    (output : H → Option User) (E : R → V) (T : K → V) :
    Seed.IsSelection (outcome U init output E T) := by
  refine ⟨fun i => QROM.acceptMass_nonneg _ _, ?_⟩
  rw [event_identity]
  exact QROM.acceptMass_le_one _ _ (by simp [prepared])

private theorem positive_part (d p : User → ℝ) {m c : ℝ}
    (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (he : ∀ B : Finset User, (∑ i ∈ B, d i) ≤ c) :
    (∑ i, d i * p i) ≤ m * c := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (he (univ.filter fun i => 0 ≤ d i)) hm)
  rw [sum_filter, mul_sum]
  refine sum_le_sum ?_
  intro i _
  by_cases h : 0 ≤ d i
  · rw [ite_eq_left h, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hp i).2 h
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hp i).1

private theorem both_parts (d p : User → ℝ) {m c : ℝ}
    (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (he : ∀ B : Finset User, |∑ i ∈ B, d i| ≤ c) :
    |∑ i, d i * p i| ≤ m * c := by
  rw [abs_le]
  refine ⟨?_, positive_part d p hm hp fun B => (abs_le.mp (he B)).2⟩
  have hn (B : Finset User) : (∑ i ∈ B, -d i) ≤ c := by
    rw [sum_neg_distrib]
    exact neg_le.mp (abs_le.mp (he B)).1
  have h := positive_part (fun i => -d i) p hm hp hn
  simp only [neg_mul, sum_neg_distrib] at h
  exact neg_le.mp h

variable [Fintype K] [Nonempty K] [Fintype S]
    {U : Table K R V → Unitary H} {x qXOF : ℕ}

omit [Nonempty K] in
private theorem weighted_events
    (E : R → V) (init : H) (output : H → Option User)
    (p : User → ℝ) (m : ℝ) (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (mass : ∑ s, w s = 1) (lab : S → User → K)
    (hhit : ∀ a, (∑ s, w s * (if a ∈ Set.range (lab s) then (1:ℝ) else 0)) ≤
      (Fintype.card User : ℝ) / Fintype.card K)
    (T : K → V) (v : User → V)
    (realized : ∀ B : Finset H, Reprogram.Realized
      (fun L => QROM.acceptMass B (prepared (U (join E L)) init)) qXOF) :
    |(∑ s, w s * score U init output E p (Plant.put (lab s) T v)) -
      score U init output E p T| ≤
      4 * m * (qXOF:ℝ)^2 * ((Fintype.card User:ℝ) / Fintype.card K) := by
  let F (s : S) := Plant.put (lab s) T v
  let d (i : User) := (∑ s, w s * outcome U init output E (F s) i) -
    outcome U init output E T i
  let rho := (Fintype.card User:ℝ) / Fintype.card K
  have pr (B : Finset User) : |∑ i ∈ B, d i| ≤ 4 * (qXOF : ℝ)^2 * rho := by
    have h := (realized (event output B)).mixed.planted w hw mass rho
      (by unfold rho; positivity) lab (by
        intro a
        apply le_trans _ (hhit a)
        refine sum_le_sum ?_
        intro s _
        by_cases e : a ∈ Set.range (lab s) <;> simp [e]) T v
    simp only [d, sum_sub_distrib]
    rw [sum_comm]
    simp only [← mul_sum, event_identity]
    exact h
  have hwtd := both_parts d p hm hp pr
  have eq :
      (∑ s, w s * score U init output E p (Plant.put (lab s) T v)) -
      score U init output E p T = ∑ i, d i * p i := by
    simp only [score, d, F, sub_mul, sum_sub_distrib, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_assoc]
  rw [eq]
  apply hwtd.trans
  unfold rho
  exact le_of_eq (by ring)

omit [Fintype K] [Fintype S] [Nonempty K] in
private theorem agree_execution {F G : ℕ → Unitary H} (z : State H) (n : ℕ)
    (h : ∀ i, i < n → F i = G i) :
    Reprogram.execute F z n = Reprogram.execute G z n := by
  unfold Reprogram.execute
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Reprogram.Queries.run, Reprogram.Queries.run, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self _)]

omit [Fintype K] [Fintype S] in
private theorem compile_calls {Q : (K → V) → Unitary H}
    (calls : Calls Q x) (init : H) (B : Finset H) :
    ∃ c : Reprogram.Circuit K V H, c.accept = B ∧
      ∀ T, Reprogram.execute (c.step T) c.start x = prepared (Q T) init := by
  induction calls with
  | fixed W =>
    exact ⟨⟨prepared W init, by simp [prepared], fun _ _ => Classical.arbitrary K,
       fun _ _ => W, fun _ _ _ _ _ => rfl, B⟩, rfl, fun _ => rfl⟩
  | @step Q t _ G addr loc ih =>
    obtain ⟨c,rfl,hc⟩ := ih
    let D : Reprogram.Circuit K V H := {
      c with
      address := fun i => if i = t then addr else c.address i
      step := fun T i => if i = t then G T else c.step T i
      local_step := by
        intro T F j ψ h
        by_cases e : j = t
        · simp only [e, ↓reduceIte] at h ⊢
          exact loc _ _ _ h
        · simp only [e, ↓reduceIte] at h ⊢
          exact c.local_step _ _ _ _ h
    }
    refine ⟨D,rfl,?_⟩
    intro T
    have eq : Reprogram.execute (D.step T) c.start t =
        Reprogram.execute (c.step T) c.start t :=
      agree_execution c.start t (fun i hi => by simp [D, ne_of_lt hi])
    change D.step T t (Reprogram.execute (D.step T) c.start t) = G T (prepared (Q T) init)
    rw [eq, hc]
    simp [D]

/-- Only adversarial XOF accesses of the public prefix enter the bound.
The entire encryption table is fixed, even for coherent mixed-tag calls. -/
theorem Prefix.weighted (h : Prefix K R V U x) (hx : x ≤ qXOF)
    (E : R → V) (init : H) (output : H → Option User)
    (p : User → ℝ) (m : ℝ) (hm : 0 ≤ m) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ m)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (mass : ∑ s, w s = 1) (lab : S → User → K)
    (hhit : ∀ a, (∑ s, w s * (if a ∈ Set.range (lab s) then (1:ℝ) else 0)) ≤
      (Fintype.card User : ℝ) / Fintype.card K)
    (T : K → V) (v : User → V) :
    |(∑ s, w s * score U init output E p (Plant.put (lab s) T v)) -
      score U init output E p T| ≤
      4 * m * (qXOF:ℝ)^2 * ((Fintype.card User:ℝ) / Fintype.card K) := by
  apply weighted_events E init output p m hm hp w hw mass lab hhit T v
  intro B
  obtain ⟨c,eq,run⟩ := compile_calls (h.capped hx E).forward init B
  unfold selector at run
  exact ⟨H,inferInstance,c,fun L => by rw [Reprogram.Circuit.prob, eq, run]⟩

end
end GHS25.Selector.Budget
