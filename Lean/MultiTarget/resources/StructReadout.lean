import StructRoute

/-! A readout follows exactly one path in the recorded history. The
decision propagates past a probe. A marking request consumes one query
index there, or stops at the corresponding list of candidates. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

def test (m : J → M) : Tree I J M Y H msg → (n : ℕ) → Option ℕ → Space I Y n → Prop
  | .done e, n, i, x => i = none ∧ visible I Y n x ∈ e
  | .gate _ a, n, i, x => test m a n i x
  | .probe p _ _ _, n, some 0, x =>
      ∃ a ∈ p.candidates (visible I Y n x), m a.1 = a.2
  | .probe _ _ _ t, n, some (j+1), x => test m t n (some j) x
  | .probe _ _ _ t, n, none, x => test m t n none x
  | .split _ _, 0, _, _ => False
  | .split _ a, n+1, i, x => test m (a x.1) n i x.2

private theorem union_iff (E : Y → Finset (Space I Y n)) (x : Space I Y (n+1)) :
    x ∈ unionEvent E ↔ x.2 ∈ E x.1 := by
  have aux (u : Y × Space I Y n) : u ∈ unionEvent E ↔ u.2 ∈ E u.1 := by
    simp [unionEvent]
  exact aux x

private theorem events (e : Finset I) (x : Space I Y n) :
    x ∈ liftEvent Y e n ↔ visible I Y n x ∈ e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x ∈ unionEvent (fun _ : Y => liftEvent Y e n) ↔ _
    rw [union_iff]
    exact ih x.2

private theorem picks (p : Line I J M H msg k) (x : Space I Y n) :
    (liftLine Y p n).probe.candidates x = p.probe.candidates (visible I Y n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.2

theorem readouts (m : J → M) (z : Y) (t : Tree I J M Y H msg) (fit : t.Fits n q k)
    (x : Space I Y n) :
    (x ∈ (build z t n q k fit).event ↔ test m t n none x) ∧
    ∀ i : Fin q, (∃ a ∈ ((build z t n q k fit).body i).probe.candidates x, m a.1 = a.2)
      ↔ test m t n (some i.val) x := by
  induction t generalizing n q with
  | done e =>
    simp only [build, Script.finish, Line.id, test, events]
    simp
  | gate u t ih =>
    rw [build]
    simp only [test]
    exact ih fit x
  | split f a ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ n =>
      rw [build]
      simp only [Script.applyGate, Script.merge, test]
      have h := ih x.1 (n:=n) (fit.2 x.1) x.2
      exact ⟨(union_iff (fun y => (build z (a y) n q k (fit.2 y)).event) x).trans h.1, h.2⟩
  | probe p U s t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ q =>
      rw [build]
      obtain ⟨h,g⟩ := ih (q:=q) fit.2.2 x
      constructor
      · rw [test]; exact h
      intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Script.cons, Fin.cases_zero, Line.post, Fin.val_zero, test, picks]
      | succ i =>
        simp only [Script.cons, Fin.cases_succ, Fin.val_succ, test]
        exact g i

open private prepare_exists from ControlCompile

theorem initialized [Nonempty I] [Nonempty Y] (t : Tree I J M Y H msg)
    (fit : t.Fits n q k) (wd : Within t d) (ψ : State I) (unit : ‖ψ‖=1) (z : Y) :
    (compile t fit ψ unit z).plan.input =
      play z t n .boot d (blank z ψ n) := by
  rw [(passes _ t fit wd).1]
  change (build z t n q k fit).first
    ((prepare_exists (Classical.arbitrary _) (blank z ψ n) ((blank_norm z ψ n).trans unit)).choose
      (EuclideanSpace.single (Classical.arbitrary _) 1)) = _
  rw [(prepare_exists _ _ ((blank_norm z ψ n).trans unit)).choose_spec]
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural
