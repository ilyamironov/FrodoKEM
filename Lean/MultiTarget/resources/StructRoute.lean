import StructStage
/-! Exact equality of all unitary passes, even on a history not reached
by the specified initial state. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

theorem lift_gate (p : Line I J M H msg k) (Y : Type) [Fintype Y] (n : ℕ) :
    (liftLine Y p n).probe.prepare = liftGate Y p.probe.prepare n ∧
    (liftLine Y p n).probe.reference = liftGate Y p.probe.reference n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · change act (fun _ : Y => (liftLine Y p n).probe.prepare) = _
      rw [ih.1]; rfl
    · change act (fun _ : Y => (liftLine Y p n).probe.reference) = _
      rw [ih.2]; rfl

theorem passes (z : Y) (t : Tree I J M Y H msg) (fit : t.Fits n q k) (wd : Within t d) :
    play z t n .boot d = (build z t n q k fit).first ∧
    ∀ i : Fin q,
      play z t n (.pre i.val) d = ((build z t n q k fit).body i).probe.prepare ∧
      play z t n (.post i.val) d = ((build z t n q k fit).body i).probe.reference := by
  induction t generalizing n q d with
  | done e =>
    rw [build]
    exact ⟨play_done .., fun _ => ⟨play_done ..,play_done ..⟩⟩
  | gate u t ih =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ wd.1).elim
    | succ d =>
      obtain ⟨h,g⟩ := ih (d:=d) fit wd.2
      rw [build]
      refine ⟨?_,fun i => ⟨?_,?_⟩⟩
      · rw [play_gate,h]; rfl
      · rw [play_gate,(g i).1]; rfl
      · rw [play_gate,(g i).2]; rfl
  | split f a ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ n =>
      cases d with
      | zero => exact (Nat.lt_irrefl _ wd.1).elim
      | succ d =>
        have h := fun y => ih y (n:=n) (d:=d) (fit.2 y) (wd.2 y)
        rw [build]
        refine ⟨?_,fun i => ⟨?_,?_⟩⟩
        · rw [play_split,funext (fun y => (h y).1)]; rfl
        · rw [play_split,funext (fun y => ((h y).2 i).1)]; rfl
        · rw [play_split,funext (fun y => ((h y).2 i).2)]; rfl
  | probe p U s t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ q =>
      cases d with
      | zero => exact (Nat.lt_irrefl _ wd.1).elim
      | succ d =>
        obtain ⟨h,g⟩ := ih (q:=q) (d:=d) fit.2.2 wd.2
        have lg := lift_gate (⟨p,U,fit.2.1,s⟩ : Line I J M H msg k) Y n
        rw [build]
        constructor
        · rw [play_probe,show advance .boot = .off from rfl,play_off z t (d:=d) wd.2]; rfl
        intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Script.cons, Fin.cases_zero, Line.post, Fin.val_zero, play_probe,
            advance, head, lg.1, lg.2, play_off z t (d:=d) wd.2, h]
          exact ⟨rfl,trivial⟩
        | succ i =>
          simp only [Script.cons, Fin.cases_succ, Fin.val_succ, play_probe,
            advance, head, (g i).1,(g i).2]
          exact ⟨rfl,rfl⟩
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural
