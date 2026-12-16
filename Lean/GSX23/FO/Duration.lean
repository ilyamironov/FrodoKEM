import FO.TreeExact

/-!
# Worst-case running time with intermediate measurements

Each branch takes one measurement and the more expensive continuation.
A gate may expand to a list of operations whose weights account separately
for baseline work and the extra cost of coin and decapsulation queries.
-/
noncomputable section
namespace FO.Poly
variable {T U J W M R C K : Type}

def duration (w : T → ℕ) : Tree T W → ℕ
  | .stop => 0
  | .step t s => w t + duration w s
  | .branch _ a b => 1 + max (duration w a) (duration w b)

def depth (s : Tree T W) : ℕ := duration (fun _ => 1) s

lemma duration_prefix (w : T → ℕ) (ts : List T) (s : Tree T W) :
    duration w (ts.foldr Tree.step s) = (ts.map w).sum + duration w s := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.foldr_cons, duration, ih, List.map_cons, List.sum_cons, add_assoc]

def relabel (f : T → U) (s : Tree T W) : Tree U W := s.bindGates (fun t => [f t])

private lemma relabel_prefix (f : T → U) (ts : List T) (s : Tree T W) :
    relabel f (ts.foldr Tree.step s) = (ts.map f).foldr Tree.step (relabel f s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (Tree.step (f t)) ih

theorem relabel_bind (f : T → U) (L : J → List T) (s : Tree J W) :
    relabel f (s.bindGates L) = s.bindGates (fun j => (L j).map f) := by
  induction s with
  | stop => rfl
  | step t s ih => rw [Tree.bindGates, relabel_prefix, ih, Tree.bindGates]
  | branch p a b ha hb => exact congrArg₂ (Tree.branch p) ha hb

variable [Fintype W]

theorem duration_bind (L : Gate M R C K W → List U) (w : U → ℕ) (b g d : ℕ)
    (hb : 1 ≤ b) (h : ∀ t, ((L t).map w).sum ≤
        b + (if t.isG then g else 0) + (if t.isD then d else 0))
    (s : Tree (Gate M R C K W) W) :
    duration w (s.bindGates L) ≤ b * depth s + g * s.cost Gate.isG + d * s.cost Gate.isD := by
  induction s with
  | stop => simp [Tree.bindGates, depth, duration, Tree.cost]
  | step t s ih =>
    rw [Tree.bindGates, duration_prefix]
    refine (add_le_add (h t) ih).trans_eq ?_
    cases t <;> simp [depth, duration, Tree.cost, Gate.isG, Gate.isD, Nat.mul_add] <;> omega
  | branch p a c ha hc =>
    simp only [Tree.bindGates, depth, duration, Tree.cost, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_max_mul_left] at ha hc ⊢
    omega

theorem depth_realTree (s : Tree (CGate M R C K W) W) : depth (realTree s) = depth s := by
  unfold depth
  induction s with
  | stop => rfl
  | step t s ih => rw [realTree, duration, duration, ih]
  | branch p a b ha hb => rw [realTree, duration, duration, ha, hb]

end FO.Poly
