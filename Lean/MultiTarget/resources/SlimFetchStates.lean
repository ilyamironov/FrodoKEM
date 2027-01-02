import SlimFetchStatesCopy
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7400
variable {γ β : Type}
open Box
namespace Read

/-- Static cost of an indexed prefix read. The prefix generator has
`users` control states and scales each generated mark by `s`. The
simulated source and the index counter are counted separately. -/
def fetchStates (users s source letters index : ℕ) :=
  index + (copyStates users s source letters + decodeStates letters)

theorem fetchStates_mono {users s source k b index : ℕ} (h : k ≤ b) :
    fetchStates users s source k index ≤ fetchStates users s source b index := by
  have hs : selectStates k ≤ selectStates b :=
    Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _) _
  have ht : stepStates k ≤ stepStates b :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _)) _)) _
  have hm : marksStates k ≤ marksStates b :=
    Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left h _)) _
  have hd : decodeStates k ≤ decodeStates b :=
    Nat.add_le_add_left (Nat.add_le_add hm (Nat.succ_le_succ h)) _
  have he : simStates source k ≤ simStates source b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _) _) hd) _

theorem fetchStates_poly {U S M L J : ℕ → ℕ}
    (hu : Poly U) (hs : Poly S) (hm : Poly M) (hl : Poly L) (hj : Poly J) :
    Poly (fun i => fetchStates (U i) (S i) (M i) (L i) (J i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have nine := Poly.const 9
  have arm : Poly (fun i => (many (α:=Bool) 4 (S i)).states) := by
    simp_rw [many_table]
    exact (hs.mul (Poly.const _)).add one
  have dispatch : Poly (fun i => dispatchCap (S i)) :=
    (Poly.const _).add (three.mul ((Poly.const _).add (three.mul (arm.add two))))
  have find : Poly (fun i => sizeCap (U i) (S i)) :=
    (Poly.const _).add (three.mul ((((hu.add one).mul nine).mul dispatch).add (Poly.const _)))
  have pre : Poly (fun i => prefixStates (U i) (S i)) :=
    ((Poly.const _).add find).add (Poly.const _)
  have sel : Poly (fun i => selectStates (L i)) :=
    (Poly.const _).add (((hl.mul (Poly.const _)).add one).add (Poly.const _))
  have step : Poly (fun i => stepStates (L i)) :=
    (Poly.const _).add (three.mul ((Poly.const _).add (three.mul (sel.add two))))
  have sim := (((hm.add one).mul nine).mul step).add (Poly.const (clear (α:=Bool) 4).states)
  have cp := pre.add ((Poly.const (prepare (α:=Bool)).states).add (three.mul sim))
  have rank : Poly (fun i => marksStates (L i)) :=
    (Poly.const _).add (hl.mul ((Poly.const _).add hl))
  have dec : Poly (fun i => decodeStates (L i)) := (Poly.const _).add (rank.add (hl.add one))
  exact hj.add (cp.add dec)

theorem slimStates_poly {U S M J : ℕ → ℕ}
    (hu : Poly U) (hs : Poly S) (hm : Poly M) (hj : Poly J) :
    Poly (fun i => fetchStates (U i) (S i) (M i) (9*M i) (J i)) :=
  fetchStates_poly hu hs hm ((Poly.const 9).mul hm) hj

variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} [Fintype γ]
    {u : ℕ → ℕ} (g : Unary u) (s : ℕ)
    {Y : ℕ → Type} {src : ∀ n, Y n → Bits} {out : ∀ n, Y n → List γ}
    (a : Uniform src out) (proj : ∀ n, X n → Y n)
    (len : ∀ n x, (src n (proj n x)).length = s*u n)
    (pref : ∀ n x, ∃ ys, input n x = src n (proj n x) ++ ys)
    {val : ∀ n, X n → List ℕ → ℕ} (index : Counter input d val)

theorem slimPrefix_states :
    ((slimPrefix g s a proj len pref index).program (α:=Bool)).states ≤
      fetchStates g.machine.states s a.machine.states (Fintype.card γ)
        (index.program (α:=Bool)).states := by
  simp only [slimPrefix,states_seq]
  exact Nat.add_le_add_left (Nat.add_le_add (copyRun_select_le a.machine g.machine s)
    (decodeMarks_le (β:=γ))) _

theorem slimPrefix_states_le {b : ℕ} (hb : Fintype.card γ ≤ b) :
    ((slimPrefix g s a proj len pref index).program (α:=Bool)).states ≤
      fetchStates g.machine.states s a.machine.states b (index.program (α:=Bool)).states :=
  (slimPrefix_states g s a proj len pref index).trans (fetchStates_mono hb)

end Read
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
