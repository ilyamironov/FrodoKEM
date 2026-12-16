import FO.Security

/-!
# Exact passive special case

With a zero decapsulation budget, the program needs no private oracle or
extra registers. Forgetting the unused decapsulation instruction preserves
both remaining query counts and every individual trial.
-/
noncomputable section
namespace FO
variable {P S M R C K W : Type} [Fintype W]

def dropDecap : Program M R C K W → List (Passive M R K W)
  | [] => []
  | .localOp A h :: s => .localOp A h :: dropDecap s
  | .coins a :: s => .coins a :: dropDecap s
  | .hash a :: s => .hash a :: dropDecap s
  | .decap _ :: s => dropDecap s

lemma dropDecap_counts (s : Program M R C K W) :
    (dropDecap s).countP Passive.isG = s.countP Gate.isG ∧
    (dropDecap s).countP Passive.isH = s.countP Gate.isH := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons t s ih =>
    cases t <;> simp [dropDecap, List.countP_cons, Passive.isG, Passive.isH,
      Gate.isG, Gate.isH, ih.1, ih.2]

lemma dropDecap_execute (g : M → R) (H : M → K) (answer : C → Option K)
    (s : Program M R C K W) (hd : s.countP Gate.isD ≤ 0) (u : Vec W) :
    execute s (rawGate g H answer) u = execute (dropDecap s) (passiveGate g H) u := by
  induction s generalizing u with
  | nil => rfl
  | cons t s ih =>
    cases t <;> simp only [List.countP_cons, Gate.isD, Bool.false_eq_true,
      ite_false, Nat.add_zero, ite_true] at hd
    · exact ih hd _
    · exact ih hd _
    · exact ih hd _
    · omega

def forgetDecap (A : CCA P M R C K W) : CPA P M R C K W := fun pk c k =>
  let a := A pk c k
  { init := a.init, unit := a.unit, code := dropDecap a.code, guess := a.guess }

lemma forgetDecap_cost (A : CCA P M R C K W) {q h : ℕ} (ha : bounded A q h 0) :
    passiveBounded (forgetDecap A) q h := by
  intro pub c k
  obtain ⟨hg,hh,_⟩ := ha pub c k
  have hcount := dropDecap_counts (A pub c k).code
  simp only [forgetDecap, hcount.1, hcount.2]
  exact ⟨hg,hh⟩

lemma no_decap_trial (E : M → R → C) (D : C → Option M)
    (A : CCA P M R C K W) {q h : ℕ} (ha : bounded A q h 0)
    (pub : P) (g : M → R) (m : M) (ρ : Coins M K) :
    explicitTrial E D (A pub) g m ρ = passiveTrial E (forgetDecap A pub) g m ρ := by
  have hd := (ha pub (E m (g m)) (presented m ρ)).2.2
  simp only [explicitTrial, passiveTrial, forgetDecap]
  rw [dropDecap_execute _ _ _ _ hd]

variable [Fintype S] [Fintype M] [DecidableEq M] [Fintype R] [Fintype K]

/-- Equality holds for every public-key encryption scheme, without spread
or correctness assumptions. The workspace and both query budgets are unchanged. -/
theorem no_decap (pk : S → P) (E : P → M → R → C) (D : S → C → Option M)
    (A : CCA P M R C K W) {q h : ℕ} (ha : bounded A q h 0) :
    ∃ B : CPA P M R C K W, passiveBounded B q h ∧
      explicitCCA pk E D A = implicitCPA pk E B := by
  refine ⟨forgetDecap A, forgetDecap_cost A ha, ?_⟩
  unfold explicitCCA implicitCPA
  congr 1
  funext s g m ρ
  exact no_decap_trial _ _ A ha (pk s) g m ρ

end FO
