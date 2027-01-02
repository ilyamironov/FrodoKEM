import PhysSetupForward
import PrepController

/-! Unmarked, forward-only evaluation of the reference controller. -/
namespace Frodo.Security.SeedOnly.Assembly.Decision
open QuantumPuncture QuantumPuncture.Rewind QuantumPuncture.Rewind.Control
open QuantumChallengeCell
open private Control.prepare_exists from ControlCompile
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 150000
set_option maxRecDepth 5000
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k : ℕ}

def plainLines (p : Fin q → Line I J M H msg k) (ψ : State I) :=
  plain (List.ofFn fun i => (p i).probe) ψ

def plainStep (p : Line I J M H msg k) (ψ : State I) :=
  p.probe.reference (p.probe.prepare ψ)

theorem succLines (p : Fin (q+1) → Line I J M H msg k) (ψ : State I) :
    plainLines p ψ = plainLines (fun i : Fin q => p i.succ) (plainStep (p 0) ψ) := by
  rw [plainLines,List.ofFn_succ,plain]
  rfl

theorem noLines (p : Fin 0 → Line I J M H msg k) (ψ : State I) :
    plainLines p ψ = ψ := by simp [plainLines,plain]

theorem linesIdentity (ψ : State I) :
    plainLines (fun _ : Fin q => (Line.id : Line I J M H msg k)) ψ = ψ := by
  induction q with
  | zero => exact noLines ..
  | succ q ih => rw [succLines]; exact ih

theorem rowLines (p : Y → Fin q → Line I J M H msg k)
    (v : State (Y × I)) (y : Y) :
    row (plainLines (fun i => Line.merge fun a => p a i) v) y =
      plainLines (p y) (row v y) := by
  induction q generalizing v with
  | zero => rw [noLines,noLines]
  | succ q ih =>
    rw [succLines,succLines]
    exact ih (fun a i => p a i.succ) _

def plainScore (s : Control.Script I J M H msg q k) (v : State I) :=
  QROM.acceptMass s.event (plainLines s.body (s.first v))

theorem consScore (p : Line I J M H msg k) (s : Control.Script I J M H msg q k) (v : State I) :
    plainScore (Control.Script.cons p s) v = plainScore s (plainStep p v) := by
  rw [plainScore,Control.Script.cons,succLines]
  simp only [Fin.cases_succ,Fin.cases_zero]
  rfl

theorem mergeScore (s : Y → Control.Script I J M H msg q k) (v : State (Y × I)) :
    plainScore (Control.Script.merge s) v = ∑ y, plainScore (s y) (row v y) := by
  rw [plainScore,Control.Script.merge,mass_rows]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (QROM.acceptMass (s y).event)
    (rowLines (fun a => (s a).body) (act (fun a => (s a).first) v) y)

theorem blankStep (z : Y) (p : Line I J M H msg k) (v : State I) (n : ℕ) :
    plainStep (liftLine Y p n) (blank z v n) = blank z (plainStep p v) n := by
  induction n with
  | zero => rfl
  | succ d ih =>
    change plainStep (Line.merge (fun _ : Y => liftLine Y p d)) (wrap z (blank z v d)) =
      wrap z (blank z (plainStep p v) d)
    ext ⟨y,i⟩
    change plainStep (liftLine Y p d) (row (wrap z (blank z v d)) y) i =
      (if y = z then blank z (plainStep p v) d i else 0)
    rw [wrap_row]
    by_cases e : y = z
    · simp [e,ih]
    · simp [e,plainStep]

def forwardTree : Control.Tree I J M Y H msg → State I → ℝ
  | .done E, ψ => QROM.acceptMass E ψ
  | .gate U t, ψ => forwardTree t (U ψ)
  | .split f t, ψ => ∑ y, forwardTree (t y) (Control.cut f y ψ)
  | .probe q _ _ t, ψ => forwardTree t (q.reference (q.prepare ψ))

theorem gateScore (s : Control.Script I J M H msg q k) (U : Unitary I) (v : State I) :
    plainScore (s.applyGate U) v = plainScore s (U v) := rfl

theorem buildScore (z : Y) (t : Control.Tree I J M Y H msg)
    (fit : t.Fits n q k) (ψ : State I) :
    plainScore (build z t n q k fit) (blank z ψ n) = forwardTree t ψ := by
  induction t generalizing n q ψ with
  | done e =>
    rw [build,plainScore,Control.Script.finish,linesIdentity,forwardTree]
    exact blank_mass z e ψ n
  | gate U t ih =>
    rw [build,forwardTree,gateScore,blank_gate]
    exact ih _ _
  | split f t ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ d =>
      rw [build,forwardTree]
      change plainScore (Control.Script.merge (fun y => build z (t y) d q k (fit.2 y)))
        (record z f d (wrap z (blank z ψ d))) = _
      rw [mergeScore]
      apply Finset.sum_congr rfl
      intro y _
      rw [record_row]
      exact ih y _ _
  | probe p U same t ih =>
    cases q with
    | zero => exact (Nat.lt_irrefl _ fit.1).elim
    | succ r =>
      rw [build,consScore,blankStep,forwardTree]
      exact ih fit.2.2 _

variable [Fintype M] [Nonempty M]

theorem planScore (s : Control.Script I J M H msg q k) (i : I)
    (v : State I) (unit : ‖v‖=1) :
    measurePlan (s.toCompiled i v unit).plan = plainScore s v := by
  rw [measurePlan,Prep.script_input]
  rfl

theorem controlScore [Nonempty I] [Nonempty Y] (t : Control.Tree I J M Y H msg)
    (fit : t.Fits n q k) (ψ : State I) (unit : ‖ψ‖ = 1) (z : Y) :
    measurePlan (Control.compile t fit ψ unit z).plan = forwardTree t ψ := by
  unfold Control.compile
  rw [planScore,buildScore]

end
end Frodo.Security.SeedOnly.Assembly.Decision
