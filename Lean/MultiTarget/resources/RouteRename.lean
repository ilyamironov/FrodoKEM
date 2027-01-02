import RouteEmbed
import MatHeaderDetect
import StructControlTape

/-! Moving between two injective encodings with a finite list of swaps.
The list may grow with the number of distinct input labels. -/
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


abbrev reserve (n : ℕ) := n+1+(n+3)
abbrev Pad (p : Profile) (n : ℕ) := List (Local (Header p) (reserve n))

theorem swapCode (x y : Register p n) :
    ∃ gs : Pad p n, gs.length ≤ 17*n+17 ∧
      ∀ (s : State (Register p (reserve n))) z,
        exec gs s (extend (Equiv.swap x y z)) = s (extend z) := by
  let i := MatrixOracle.Detect.flag n
  let j : Scratch n (n+3) := Function.Embedding.refl _
  let l := move j x y (0 : Fin 1)
  let flip : Local (Header p) (reserve n) := .x i
  have changeOne (s : State (Register p (reserve n))) (z : Register p n) (b : Bool) :
      flip.run s (record z (!b)) = s (record z b) := by
    have t := toggle_put z.1 (record z b).2 i (fun _ => true) (by intros; rfl) s
    change flip.run s (z.1,put (record z b).2 i true) = _ at t
    have eq : put (record z b).2 i true = (record z (!b)).2 := by
      change put (packed z.2 (fun _ : Fin 1 => b) (fun _ : Fin (n+3) => false)) (work n (n+3) (0 : Fin 1)) true = _
      rw [packed_put]
      have f : put (fun _ : Fin 1 => b) 0 true = fun _ => !b := by
        funext a; rw [Subsingleton.elim a 0,put_here]; cases b <;> rfl
      rw [f];rfl
    rw [eq] at t
    exact t
  have mid (s : State (Register p (reserve n))) :
      exec (l.map Physical.HeaderGate.Atom.lower) s = eval l s := by
    suffices ∀ (a : List (Physical.HeaderGate.Atom (Header p) (reserve n))) (s : State _),
      exec (a.map Physical.HeaderGate.Atom.lower) s = eval a s from this _ s
    intro a
    induction a with
    | nil => intro; rfl
    | cons g a ih => intro v; exact ih (g.lower.run v)
  refine ⟨[flip] ++ l.map Physical.HeaderGate.Atom.lower ++ [flip],?_,?_⟩
  · have h : l.length ≤ 17*n+15 := move_bound ..
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  intro s z
  have m : Runs l (record z true) (record (Equiv.swap x y z) true) :=
    move_run j (fun _ => false) (fun _ => rfl) z x y (fun _ => true) 0
  rw [← record_zero,← record_zero,chain_cat,chain_cat,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply]
  exact (changeOne _ _ true).trans ((congrArg (fun v : State _ => v (record _ true))
    (mid (flip.run s))).trans ((m.pull (flip.run s)).trans (changeOne s z false)))

theorem renamePart (s : Finset I) (e f : I ↪ Register p n) :
    ∃ gs : Pad p n, gs.length ≤ (17*n+17)*s.card ∧
      ∀ (t : State (Register p (reserve n))) i, i ∈ s ∨ e i = f i →
        exec gs t (extend (f i)) = t (extend (e i)) := by
  induction s using Finset.induction_on generalizing e with
  | empty => exact ⟨[],by simp,fun _ i hi => by rw [hi.resolve_left (by simp)];rfl⟩
  | @insert i s fresh ih =>
    obtain ⟨a,ha,action⟩ := swapCode (e i) (f i)
    let g := Equiv.swap (e i) (f i)
    let e' := e.trans g.toEmbedding
    obtain ⟨b,hb,h⟩ := ih e'
    refine ⟨a ++ b,?_,?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem fresh,Nat.mul_succ];omega
    intro t j hj
    rw [chain_cat,LinearIsometryEquiv.trans_apply]
    have am : exec a t (extend (e' j)) = t (extend (e j)) := action t _
    rcases hj with hj|fixed
    · rcases Finset.mem_insert.mp hj with rfl|mem
      · exact (h _ _ (Or.inr (show e' j = f j by simp [e',g]))).trans am
      · exact (h _ _ (Or.inl mem)).trans am
    · have eq : e' j = f j := by
        by_cases hj : j = i
        · subst j; simp [e',g]
        exact (Equiv.swap_apply_of_ne_of_ne (e.injective.ne hj)
          (show e j ≠ f i by rw [fixed]; exact f.injective.ne hj)).trans fixed
      exact (h _ _ (Or.inr eq)).trans am

theorem renameAll (e f : I ↪ Register p n) :
    ∃ gs : Pad p n, gs.length ≤ (17*n+17)*Fintype.card I ∧
      ∀ (t : State (Register p (reserve n))) i,
        exec gs t (extend (f i)) = t (extend (e i)) := by
  obtain ⟨a,b,c⟩ := renamePart Finset.univ e f
  exact ⟨a, by simpa using b, fun t i => c t i (.inl (Finset.mem_univ _))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
