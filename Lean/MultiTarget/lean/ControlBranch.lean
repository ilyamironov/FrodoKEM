import BranchLower
import ControlCompile

/-! Compilation interface for trees with a hidden-dependent reply. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Branch
open scoped Classical
noncomputable section

variable {I J M H Y : Type} [Fintype I] [Fintype Y] [Fintype M] [Nonempty M]
    {msg : H → J → M}

private theorem inhabited_of_unit (ψ : State I) (unit : ‖ψ‖=1) : Nonempty I := by
  by_contra e
  have : ψ = 0 := by ext i; exact (e ⟨i⟩).elim
  simp [this] at unit

def compile (t : Tree I J M Y H msg) {n q k : ℕ} (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) :
    Control.Compiled (Control.Space (M × I) (Y ⊕ M) n) J M H msg q k :=
  letI : Nonempty I := inhabited_of_unit ψ unit
  let a := Classical.arbitrary M
  Control.compile (t.lower a) (t.lower_fits a fit) (put a ψ) ((put_norm a ψ).trans unit) (.inr a)

theorem compile_score (t : Tree I J M Y H msg) {n q k : ℕ} (fit : t.Fits n q k)
    (ψ : State I) (unit : ‖ψ‖=1) (h : H) :
    (compile t fit ψ unit).score h = t.score h ψ := by
  let _ : Nonempty I := inhabited_of_unit ψ unit
  unfold compile
  let a := Classical.arbitrary M
  exact (Control.compile_score (t.lower a) (t.lower_fits a fit) (put a ψ)
    ((put_norm a ψ).trans unit) h (.inr a)).trans (t.lower_score a h ψ)

end
end Frodo.Security.QuantumPuncture.Rewind.Branch
