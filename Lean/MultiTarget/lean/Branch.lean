import Model

namespace Frodo.Security.QuantumPuncture.Rewind.Branch
open scoped Classical
noncomputable section

inductive Tree (I J M Y H : Type) [Fintype I] (msg : H → J → M) where
  | done (E : Finset I)
  | gate (U : Unitary I) (t : Tree I J M Y H msg)
  | split (f : I → Y) (t : Y → Tree I J M Y H msg)
  | probe (q : Probe I J M) (U : H → Unitary I)
      (same : ∀ h ψ, q.reference (keep (q.layer (msg h)).marked ψ) =
        U h (keep (q.layer (msg h)).marked ψ)) (t : Tree I J M Y H msg)

  | ask (cand : Finset (J × M)) (ref : M) (key : H → M)
      (same : ∀ h, ¬(∃ a ∈ cand, msg h a.1 = a.2) → key h = ref) (t : M → Tree I J M Y H msg)

variable {I J M Y H : Type} [Fintype I] {msg : H → J → M}

def Tree.score [Fintype Y] (h : H) : Tree I J M Y H msg → State I → ℝ
  | .done E, ψ => QROM.acceptMass E ψ
  | .gate U t, ψ => t.score h (U ψ)
  | .split f t, ψ => ∑ y, (t y).score h (Control.cut f y ψ)
  | .probe q U _ t, ψ => t.score h (U h (q.prepare ψ))

  | .ask _ _ key _ t, ψ => (t (key h)).score h ψ

def Tree.Fits : Tree I J M Y H msg → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _ => True
  | .gate _ t, n, q, k => t.Fits n q k
  | .split _ t, n, q, k => 0 < n ∧ ∀ y, (t y).Fits (n-1) q k
  | .probe p _ _ t, n, q, k => 0 < q ∧ p.cost ≤ k ∧ t.Fits n (q-1) k
  | .ask cand _ _ _ t, n, q, k => 0 < n ∧ 0 < q ∧ cand.card ≤ k ∧ ∀ y, (t y).Fits (n-1) (q-1) k
end
end Frodo.Security.QuantumPuncture.Rewind.Branch
