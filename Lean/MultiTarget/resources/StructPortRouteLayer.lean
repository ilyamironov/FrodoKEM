import StructExpr
import SparseCircuit
import StructControlTape

/-! Sequential computation of an entire vector of Boolean expressions.
The same scratch wires serve every output. Input lines may alias. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.Reversible QuantumSparseStorage.SlotGates
open QuantumPuncture Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 7000
variable {H I O : Type} {n k : ℕ} [Fintype O]

structure Layer (F : O → Expr I) (n k : ℕ) where
  src : I → Fin n
  dst : O → Fin n
  tmp : Fin (3*k+2) → Fin n
  apart : ∀ j i, src i ≠ dst j
  away : ∀ i j, src i ≠ tmp j
  far : ∀ i j, dst i ≠ tmp j
  inj : Function.Injective tmp
  bound : layerCost F ≤ k

theorem size_le (F : O → Expr I) (j : O) : (F j).size ≤ layerCost F := by
  unfold layerCost
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => (clean (F i)).gates)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [clean_cost]
  omega

variable {F : O → Expr I} (a : Layer F n k)
def Layer.mem (j : O) (t : Fin (3*(F j).size+2)) : Fin (3*k+2) :=
  Fin.castLE (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((size_le F j).trans a.bound)) 2) t

def Layer.issue (H : Type) (j : O) :=
  StructExpr.emit H (F j) a.src (a.dst j) (a.tmp ∘ a.mem j)

def Layer.emit (H : Type) := Finset.univ.toList.flatMap (a.issue H)

theorem Layer.budget_list (xs : List O) (nd : xs.Nodup) (mem : ∀ j, j ∈ xs)
    (H : Type) (width : ℕ) :
    (xs.flatMap (a.issue H)).length ≤ 78 * layerCost F ∧ cost width (xs.flatMap (a.issue H)) ≤ 78 * layerCost F := by
  have aux (S : Finset O) (l : List O) (nd : l.Nodup) (eq : l.toFinset = S) :
      (l.flatMap (a.issue H)).length ≤ 78 * ∑ j ∈ S, (clean (F j)).gates ∧
      cost width (l.flatMap (a.issue H)) ≤ 78 * ∑ j ∈ S, (clean (F j)).gates := by
    subst S
    induction l with
    | nil => simp [cost]
    | cons j l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.length_append,cost_cat,List.toFinset_cons,
        Finset.sum_insert (by simpa using fresh),Nat.mul_add,clean_cost]
      exact ⟨Nat.add_le_add (StructExpr.length_le ..) (ih nd).1,
        Nat.add_le_add (StructExpr.gates_le ..) (ih nd).2⟩
  exact aux _ xs nd (by ext; simp [mem])

theorem Layer.budget (H : Type) (width : ℕ) :
    (a.emit H).length ≤ 78 * layerCost F ∧ cost width (a.emit H) ≤ 78 * layerCost F := by
  exact a.budget_list _ Finset.univ.nodup_toList (by simp) H width

variable [Fintype H] [DecidableEq O]
theorem Layer.action_list (xs : List O) (nd : xs.Nodup) (mem : ∀ j, j ∈ xs)
    (u : I → Bool) (E : (O → Bool) → Core H n)
    (src : ∀ y, (E y).2 ∘ a.src = u)
    (free : ∀ y i, (E y).2 (a.tmp i) = false)
    (write : ∀ y j v, ((E y).1,Physical.HeaderGate.put (E y).2 (a.dst j) v) =
      E (Function.update y j (y j ^^ v)))
    (y : O → Bool) (s : State (Core H n)) :
    chain (xs.flatMap (a.issue H)) s (E (copied F u y)) = s (E y) := by
  let applyList (l : List O) (z : O → Bool) :=
    fun j => if j ∈ l then z j ^^ (F j).eval u else z j
  have aux (l : List O) (nd : l.Nodup) (z : O → Bool) (t : State (Core H n)) :
      chain (l.flatMap (a.issue H)) t (E (applyList l z)) = t (E z) := by
    induction l generalizing z t with
    | nil =>
      have eq : applyList [] z = z := by funext j; simp [applyList]
      rw [eq];rfl
    | cons j l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      let z' := Function.update z j (z j ^^ (F j).eval u)
      have step : applyList (j::l) z = applyList l z' := by
        funext i
        by_cases e : i = j
        · subst i; simp [applyList,z',fresh]
        · simp [applyList,z',e]
      rw [List.flatMap_cons,chain_cat,LinearIsometryEquiv.trans_apply,step,ih nd]
      have one := StructExpr.ok (F j) a.src (a.dst j) (a.tmp ∘ a.mem j) (a.apart j)
        (fun i t => a.away i _) (fun t => a.far j _) (a.inj.comp (fun _ _ h => Fin.ext
          (congrArg (@Fin.val (3*k+2)) h))) (E z) (fun i => free z _) t
      rw [src,write] at one
      exact one
  have eq : copied F u y = applyList xs y := by
    rw [copied_eval]
    funext j
    unfold applyList
    rw [ite_eq_left (mem j)]
    rfl
  rw [eq]
  exact aux _ nd _ _

theorem Layer.action (u : I → Bool) (E : (O → Bool) → Core H n)
    (src : ∀ y, (E y).2 ∘ a.src = u)
    (free : ∀ y i, (E y).2 (a.tmp i) = false)
    (write : ∀ y j v, ((E y).1,Physical.HeaderGate.put (E y).2 (a.dst j) v) =
      E (Function.update y j (y j ^^ v)))
    (y : O → Bool) (s : State (Core H n)) :
    chain (a.emit H) s (E (copied F u y)) = s (E y) := by
  exact a.action_list _ Finset.univ.nodup_toList (by simp) u E src free write y s

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
