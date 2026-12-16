import FO.Hardware
import FO.CleanTree
import FO.Prepare

/-!
# Running time on an adaptive path

The unit is one bounded source, oracle or word block. A pulse has one
base block, including any address computation and its inverse. We
add the lengths of the expanded reversible blocks, cell circuit and
initial preparation. The separate maxima for depth and query counts
need not be attained along the same branch.
-/
noncomputable section
namespace FO.Poly
variable {M C W : Type} [Fintype W] {ℓ n : ℕ}

/-- Charge beyond the baseline of three per source step. The four
exchanges come from two reflections, each bracketed by an exchange. -/
def coinExtra (ℓ q : ℕ) : ℕ :=
  1248*q^2 + 352*q + 50 + 8*ℓ

/-- Each of the three decapsulation phases computes and erases a route. -/
def decapExtra (q : ℕ) : ℕ := 108*q + 48

theorem emitted_cost (q : ℕ) (t : Gate M (Bits ℓ) C (Bits n) W) :
    ((emit t).map (fun o => ((expand o).map (gates q)).sum)).sum =
      match t with
      | .localOp _ _ => 1
      | .coins _ => 3 + coinExtra ℓ q
      | .hash _ => 3
      | .decap _ => 3 + decapExtra q := by
  cases t <;> simp only [emit, expand, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, gates, Hadamard.elementary_length, coinExtra, decapExtra] <;> ring

private theorem emitted_bound (q : ℕ) (t : Gate M (Bits ℓ) C (Bits n) W) :
    ((emit t).map (fun o => ((expand o).map (gates q)).sum)).sum ≤
      3 + (if t.isG then coinExtra ℓ q else 0) + (if t.isD then decapExtra q else 0) := by
  rw [emitted_cost]
  cases t <;> simp [Gate.isG, Gate.isD]

/-- Two boundary operations, one bit-preparation gate per hash bit, and
the maximum weighted execution time on a root-to-leaf path. -/
def timeBound (ℓ n qG qD T : ℕ) : ℕ :=
  let q := qG + 2
  2 + n + (3*T + coinExtra ℓ q * qG + decapExtra q * qD)

theorem execution_time (s : Tree (CGate M (Bits ℓ) C (Bits n) W) W) {qG qD T : ℕ}
    (hg : s.cost CGate.isG ≤ qG) (hd : s.cost CGate.isD ≤ qD) (ht : depth s ≤ T) :
    2 + (Prepare.prepare n).length +
      duration (gates (qG+2)) (((realTree s).bindGates emit).bindGates expand) ≤
      timeBound ℓ n qG qD T := by
  rw [Prepare.prepare_length, duration_expand]
  apply Nat.add_le_add_left
  refine (duration_bind emit _ 3 (coinExtra ℓ (qG+2)) (decapExtra (qG+2))
    (by decide) (emitted_bound (qG+2)) (realTree s)).trans ?_
  rw [depth_realTree, realTree_costG, realTree_costD]
  exact add_le_add (add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ hg))
    (Nat.mul_le_mul_left _ hd)

end FO.Poly
