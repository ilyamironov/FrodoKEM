import FO.Sparse
import FO.Tree

/-!
# Sparse support throughout an adaptive interaction

Each state at a node of the logical simulation, including both states at a
branch, vanishes on private databases larger than the maximum path budget.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R C K W I T : Type} [Fintype M]

def Tree.everyState (L : T → Vec I → Vec I) (obs : I → W) (P : Vec I → Prop) :
    Tree T W → Vec I → Prop
  | .stop, u => P u
  | .step t s, u => P u ∧ s.everyState L obs P (L t u)
  | .branch p s t, u => P u ∧ s.everyState L obs P (cut (p ∘ obs) u) ∧
      t.everyState L obs P (cut (fun i => ¬p (obs i)) u)

lemma Sparse.weaken {n q : ℕ} {u : St M R W} (hu : Sparse n u) (h : n ≤ q) : Sparse q u :=
  fun d w hq => hu d w (lt_of_le_of_lt h hq)

lemma Sparse.project {n : ℕ} {u : St M R W} (hu : Sparse n u) (p : DB M R × W → Prop) :
    Sparse n (cut p u) := by
  intro d w h
  simp [cut, hu d w h]

variable [Fintype R] [DecidableEq M] [Fintype W]

theorem sparse_tree_from (s : Tree (Gate M R C K W) W) (test : M → Prop) (g : M → R)
    (H : M → K) (answer : DB M R → C → Option K) (u : St M R W) {n q : ℕ}
    (hu : Sparse n u) (hq : n + s.cost Gate.isG ≤ q) :
    s.everyState (simGate test g H answer) Prod.snd (Sparse q) u := by
  induction s generalizing u n with
  | stop => exact hu.weaken (by omega)
  | step t s ih =>
    rw [Tree.cost] at hq
    refine ⟨hu.weaken (by omega), ?_⟩
    have hn : n + s.cost Gate.isG ≤ q := by omega
    cases t with
    | localOp A hA => exact ih _ (hu.gate hA) hn
    | coins a => exact ih _ (hu.g test g a) (by simp only [Gate.isG,ite_true] at hq; omega)
    | hash a => exact ih _ (hu.read a (fun _ => H)) hn
    | decap a => exact ih _ (hu.read a answer) hn
  | branch p s t ihs iht =>
    rw [Tree.cost] at hq
    exact ⟨hu.weaken (by omega), ihs _ (hu.project _) (by omega), iht _ (hu.project _) (by omega)⟩

theorem sparse_tree (s : Tree (Gate M R C K W) W) (test : M → Prop) (g : M → R)
    (H : M → K) (answer : DB M R → C → Option K) (v : Vec W) :
    s.everyState (simGate test g H answer) Prod.snd (Sparse (s.cost Gate.isG)) (blank v) :=
  sparse_tree_from s test g H answer _ (sparse_blank v) (by omega)

end FO
