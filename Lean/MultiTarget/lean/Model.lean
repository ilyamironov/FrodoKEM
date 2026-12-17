import SecurityProofs.Quantum.RewindIND

namespace Frodo.Security.QuantumPuncture.Rewind.Control
open scoped Classical
noncomputable section

inductive Tree (I J M Y H : Type) [Fintype I] (msg : H → J → M) where
  | done (E : Finset I)
  | gate (U : Unitary I) (t : Tree I J M Y H msg)
  | split (f : I → Y) (t : Y → Tree I J M Y H msg)
  | probe (q : Probe I J M) (U : H → Unitary I)
      (same : ∀ h ψ, q.reference (keep (q.layer (msg h)).marked ψ) =
        U h (keep (q.layer (msg h)).marked ψ)) (t : Tree I J M Y H msg)

variable {I J M Y H : Type} [Fintype I] {msg : H → J → M}

def cut (f : I → Y) (y : Y) (ψ : State I) : State I :=
  WithLp.toLp 2 fun i => if f i = y then ψ i else 0

def Tree.score [Fintype Y] (h : H) : Tree I J M Y H msg → State I → ℝ
  | .done E, ψ => QROM.acceptMass E ψ
  | .gate U t, ψ => t.score h (U ψ)
  | .split f t, ψ => ∑ y, (t y).score h (cut f y ψ)
  | .probe q U _ t, ψ => t.score h (U h (q.prepare ψ))

def Tree.Fits : Tree I J M Y H msg → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _ => True
  | .gate _ t, n, q, k => t.Fits n q k
  | .split _ t, n, q, k => 0 < n ∧ ∀ y, (t y).Fits (n-1) q k
  | .probe p _ _ t, n, q, k => 0 < q ∧ p.cost ≤ k ∧ t.Fits n (q-1) k
end
end Frodo.Security.QuantumPuncture.Rewind.Control
