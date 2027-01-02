import StructExprBuild

/-! Reusable, linear-size reversible Boolean formula synthesis on explicit
wire addresses. The outputs need not be zero and input wires may alias.
Only X, CNOT and Toffoli occur in the emitted program. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructExpr
open QuantumPuncture QuantumSparseStorage.Reversible NormalForm.BitCircuit
open Physical.HeaderGate Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {H I : Type} {n : ℕ}


def location (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n) : Bank I n :=
  ⟨src,dst,fun j => if h : j < 3*e.size+2 then tmp ⟨j,h⟩ else dst,3*e.size+1⟩

def emit (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n) : List (Local H n) :=
  finish (location e src dst tmp) H e

theorem ok [Fintype H] (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n)
    (d : ∀ i, src i ≠ dst) (away : ∀ i j, src i ≠ tmp j) (far : ∀ j, dst ≠ tmp j)
    (inj : Function.Injective tmp) (x : Core H n) (clean : ∀ j, x.2 (tmp j) = false)
    (s : State (Core H n)) :
    chain (emit H e src dst tmp) s (x.1,put x.2 dst (e.eval (x.2 ∘ src))) = s x := by
  let B := location e src dst tmp
  have atPos (j : ℕ) (hj : j ≤ B.cap) :
      B.pos j = tmp ⟨j,by exact Nat.lt_succ_of_le hj⟩ := by
    simp only [B,location,dite_eq_left (show j < 3*e.size+2 from Nat.lt_succ_of_le hj)]
  have h : Good B := by
    refine ⟨d,?_,?_,?_⟩
    · intro i j hj; rw [atPos j hj]; exact away _ _
    · intro j hj; rw [atPos j hj]; exact (far _).symm
    · intro i j hi hj ne
      rw [atPos i hi,atPos j hj]
      exact inj.ne (fun he => ne (congrArg Fin.val he))
  have fr : Fresh B 0 x.2 := by
    intro i _ hi; rw [atPos i hi]; exact clean _
  exact finish_ok H h e x.2 fr (by simp [B,location,root]) x.1 s

theorem build_size (B : Bank I n) (H : Type) (e : Expr I) (j : ℕ) :
    (build B H e j).length ≤ 74 * e.size + 1 := by
  induction e generalizing j with
  | var => simp [build,Expr.size]
  | bit v => cases v <;> simp [build,Expr.size]
  | lut f a b c ha hb hc =>
    have ta := ha j
    have tb := hb (root a j+1)
    have tc := hc (root b (root a j+1)+1)
    have u := synthesis_size f
    simp only [build,lut,List.length_append,List.length_map,Expr.size]
    omega

theorem length_le (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n) :
    (emit H e src dst tmp).length ≤ 78*(2*e.size+1) := by
  have z := build_size (location e src dst tmp) H e 0
  simp only [emit,finish,undo,List.length_append,List.length_map,List.length_reverse,
    List.length_cons,List.length_nil]
  omega

def simple (g : Local H n) := ∀ a, g.gates a = 1 ∧ g.scratch a = 0

theorem plain_build (B : Bank I n) (H : Type) (e : Expr I) (j : ℕ) :
    ∀ g ∈ build B H e j, simple g := by
  induction e generalizing j with
  | var => simp [build,simple,Local.gates,Local.scratch]
  | bit v => cases v <;> simp [build,simple,Local.gates,Local.scratch]
  | lut f a b c ha hb hc =>
    intro g hg
    simp only [build,List.mem_append,lut,List.mem_map] at hg
    rcases hg with ((ea|eb)|ec)|⟨u,_,rfl⟩
    · exact ha _ g ea
    · exact hb _ g eb
    · exact hc _ g ec
    · cases u <;> exact fun _ => ⟨rfl,rfl⟩

theorem plain (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n) :
    ∀ g ∈ emit H e src dst tmp, simple g := by
  intro g hg
  simp only [emit,finish,List.mem_append,List.mem_singleton,undo,List.mem_map,List.mem_reverse] at hg
  rcases hg with (h|rfl)|⟨u,hu,rfl⟩
  · exact plain_build _ _ _ _ _ h
  · exact fun _ => ⟨rfl,rfl⟩
  · have z := plain_build _ _ _ _ _ hu
    cases u <;> exact z

theorem gates_le (H : Type) (e : Expr I) (src : I → Fin n) (dst : Fin n) (tmp : Fin (3*e.size+2) → Fin n) (a : ℕ) :
    cost a (emit H e src dst tmp) ≤ 78*(2*e.size+1) := by
  have eq (xs : List (Local H n)) (h : ∀ g ∈ xs, simple g) : cost a xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      have tail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp only [cost] at tail ⊢
      rw [List.map_cons,List.sum_cons,(h g (by simp) a).1,tail,List.length_cons,add_comm]
  rw [eq _ (plain H e src dst tmp)]
  exact length_le H e src dst tmp

end
end Frodo.Security.SeedOnly.UniformGate.StructExpr
