import FO.Main

/-! Decision trees add projective measurements and classical control over
the subsequent oracle schedule. Branches use unnormalized amplitudes.
The cost is the maximum along a path, separately for each oracle. -/
noncomputable section
open scoped Classical
namespace FO
inductive Tree (T W : Type) where
  | stop
  | step (t : T) (next : Tree T W)
  | branch (test : W → Prop) (yes no : Tree T W)

variable {T W I J U : Type}

def Tree.cost (active : T → Bool) : Tree T W → ℕ
  | .stop => 0
  | .step t s => (if active t then 1 else 0) + s.cost active
  | .branch _ a b => max (a.cost active) (b.cost active)

def Tree.bindGates (L : T → List U) : Tree T W → Tree U W
  | .stop => .stop
  | .step t s => (L t).foldr Tree.step (s.bindGates L)
  | .branch p a b => .branch p (a.bindGates L) (b.bindGates L)

def Tree.eval [Fintype I] (L : T → Vec I → Vec I) (obs : I → W)
    (win : W → Prop) : Tree T W → Vec I → ℝ
  | .stop, u => mass (cut (win ∘ obs) u)
  | .step t s, u => s.eval L obs win (L t u)
  | .branch p a b, u =>
    a.eval L obs win (cut (p ∘ obs) u) + b.eval L obs win (cut (fun i => ¬p (obs i)) u)

def Tree.All (f : T → Prop) : Tree T W → Prop
  | .stop => True
  | .step t s => f t ∧ s.All f
  | .branch _ a b => a.All f ∧ b.All f

end FO
