import RouteFibers

/-! Multiplex actual local gate lists, including controlled H and phase
gates. The selector stays coherent across the entire computation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {D : J → Type} [∀ j, Fintype (D j)] (U : ∀ j, Unitary (D j))

theorem familyMax (s : ∀ j, Exact p (U j)) : ∃ n, ∀ j, Realizes p n (U j) := by
  choose a f gs ok using s
  let m := Finset.univ.sup a
  have le (j : J) : a j ≤ m := Finset.le_sup (f:=a) (Finset.mem_univ j)
  refine ⟨m,fun j => ?_⟩
  let idx : Fin (a j) ↪ Fin m :=
    ⟨Fin.castLE (le j),fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)⟩
  exact ⟨(f j).trans (increase (le j)),(gs j).map (Placement.wire idx),
    nest (f:=f j) (g:=increase (le j)) (ok j) (widen idx (fun _ => false) (gs j))⟩

theorem allArms (s : ∀ j, Exact p (U j)) : ∃ n, Together U p n := by
  obtain ⟨n,t⟩ := familyMax U s
  unfold Realizes at t
  choose f gs ok using t
  let N := n+2+Fintype.card J
  let e := group p (n+2) (fun j => (f j).trans (tagging false))
  have part (S : Finset J) : ∃ xs : Pad p N, ∀ j,
      Along (fun i => extend (e ⟨j,i⟩)) (choice U j S) (exec xs) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨[],fun j => ?_⟩
      simp only [choice,Finset.notMem_empty,ite_false]
      exact fun _ _ h => h
    | @insert j S fresh ih =>
      obtain ⟨a,ha⟩ := Together.place _ (singleArm U f gs ok j) le_rfl e
      obtain ⟨b,hb⟩ := ih
      refine ⟨a ++ b,fun i => ?_⟩
      have eq : choice U i (insert j S) = (choice U i {j}).trans (choice U i S) := by
        by_cases h : i = j
        · subst i; simp only [choice,Finset.mem_insert_self,Finset.mem_singleton,ite_true,
            ite_eq_right fresh];rfl
        · simp only [choice,Finset.mem_insert,Finset.mem_singleton,h,false_or,ite_false];rfl
      rw [chain_cat,eq];exact (ha i).then_gate (hb i)
  obtain ⟨a,ha⟩ := part Finset.univ
  refine ⟨reserve N,e.trans (extEmb p _),a,fun j => ?_⟩
  have hj := ha j
  simp only [choice, Finset.mem_univ, ite_true] at hj
  exact hj

theorem Exact.act (V : J → Unitary I) (s : ∀ j, Exact p (V j)) :
    Exact p (QuantumChallengeCell.act V) := by
  obtain ⟨l,e,g,h⟩ := allArms (D:=fun _ => I) V s
  let f : J × I ↪ (Σ _ : J, I) :=
    ⟨fun z => ⟨z.1,z.2⟩,by rintro ⟨j,i⟩ ⟨r,x⟩ he; simpa using he⟩
  refine ⟨l,f.trans e,g,?_⟩
  rintro a b ab ⟨j,i⟩
  rw [QuantumChallengeCell.act_apply]
  exact h j (WithLp.toLp 2 fun x => a (j,x)) b (fun k => ab (j,k)) i

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
