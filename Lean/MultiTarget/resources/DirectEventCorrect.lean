import DirectEventSubmit

/-! The classifier and its terminal test compute the reference predicate
for arbitrary dirty records, all modes and all probe indices. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)

open private QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.liftProbe from BranchLower
variable (T : Table p) (g : G₁ p)

theorem visit_ok (a : Reply p → History p u c → Target p w u c) (k : Continue p w u c)
    (ih : Continues V m b k a)
    (h : History p u c) (l : List (Slot u c)) (i : Option ℕ)
    (x : Physical.Label p w n) (cmd : Command p w u) :
    result V m b x (visit V (headOf V h l i x) k cmd) = true ↔
      reference V m b (send T g cmd a h) l i x := by
  cases cmd with
  | idle => exact ih _ _ _ _ x
  | gate r =>
    rw [send,reference,Transport.realize,Branch.Tree.lower,Control.Structural.test]
    exact ih _ _ _ _ x
  | expand =>
    rw [send,reference,Transport.realize,Branch.Tree.lower,Control.Structural.test]
    exact ih _ _ _ _ x
  | transform =>
    rw [send,reference,Transport.realize,Transport.realize,Transport.realize]
    split
    · cases i with
      | none =>
        simp only [visit,headOf,reduceCtorEq,ite_false,Branch.Tree.lower,Control.Structural.test]
        exact ih (idle p) h l none x
      | some i =>
        cases i with
        | zero =>
          simp only [visit,headOf,ite_true,Branch.Tree.lower,Control.Structural.test,
            result,evaluate,Branch.liftProbe,Transport.fused,TwoMarks.probe]
          rw [laneLabels_ok]
          exact mark_iff V m _
        | succ i =>
          simp only [visit,headOf,Option.some.injEq,Nat.succ_ne_zero,ite_false,
            Branch.Tree.lower,Control.Structural.test]
          exact ih (idle p) h l (some i) x
    next bad => exact (bad (fun _ _ => rfl)).elim
  | observe j =>
    rw [send,reference,Transport.realize]
    cases n with
    | zero => simp [visit,headOf,tags,Branch.Tree.lower,Control.Structural.test,result,evaluate]
    | succ n =>
      obtain ⟨e,y⟩ := x
      rcases e with ((z|_)|_)
      · simp only [visit,headOf,tags,compress,Branch.Tree.lower,Control.Structural.test]
        exact ih (z.2.2.2 0,(idle p).2) h l i y
      · simp [visit,headOf,tags,compress,Branch.Tree.lower,Control.Structural.test,result,evaluate]
      · simp [visit,headOf,tags,compress,Branch.Tree.lower,Control.Structural.test,result,evaluate]
  | challenge j =>
    rw [send,visit]
    split
    next room =>
      change (h.entries j).length < c at room
      rw [dite_eq_left room]
      dsimp only
      erw [issued,reference,Transport.realize]
      exact ih _ _ _ _ x
    next full =>
      rw [dite_eq_right (show ¬(h.entries j).length < c from full)]
      simp [reference,Transport.realize,Branch.Tree.lower,Control.Structural.test,result,evaluate]
  | submit j ct => exact submit_ok V m b a k ih h l i x j ct

variable [NeZero u]

theorem scan_ok (ls : List (Layer p w u)) (r : Line p w u) (h : History p u c)
    (l : List (Slot u c)) (i : Option ℕ) (x : Physical.Label p w n) :
    result V m b x (scan V ls r (headOf V h l i x)) = true ↔
      reference V m b (execute T g ls r h) l i x := by
  induction ls generalizing r h l i n with
  | nil =>
    cases i <;> simp only [scan,headOf,result,evaluate,reference,execute,Transport.realize,
      Branch.Tree.lower,Control.Structural.test,Finset.mem_product,Finset.mem_singleton,
      Finset.mem_filter,Finset.mem_univ,true_and,and_true,Bool.and_eq_true,decide_eq_true_eq,
      ite_true,reduceCtorEq,ite_false,false_and]
  | cons a as ih =>
    rw [scan,execute]
    exact visit_ok V m b T g _ _ (fun _ _ _ _ {_} _ => ih _ _ _ _ _) _ _ _ _ _


end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
