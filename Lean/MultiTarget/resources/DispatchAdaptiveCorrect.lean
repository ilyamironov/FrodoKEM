import DispatchAdaptiveStep
import DirectEventRead
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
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
open Control.Structural (Pass Inst tick)
open QuantumChallengeCell
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p)

variable [NeZero u] (op : Opcode p) (ops : List (Opcode p)) (r : Cursors p w u)

theorem command_ok (a : Reply p → History p u c → Target p w u c)
    (ih : Continues V T g b op ops r a)
    (h : History p u c) (l : List (Slot u c)) (A : Pass) (i d : ℕ)
    (x : Physical.Label p w n) (cmd : Command p w u) :
    meaning V T g b (step V op ops r (headOf V h l none x) A i d cmd) =
      reference V b (send T g cmd a h) l A i d x := by
  cases cmd with
  | idle => exact ih (idle p) h l A i d x
  | gate z | expand =>
    rw [step,route.eq_def,send,reference,Transport.realize,Branch.Tree.lower]
    cases i with
    | zero =>
      by_cases boot : A = .boot <;>
        simp [tick,seek,ordinary,boot,emit,meaning,Code.position,Code.meaning]
    | succ i => rw [tick]; exact ih (idle p) h l A i d x
  | transform =>
    rw [step,route.eq_def,send,reference,Transport.realize,Transport.realize,Transport.realize]
    rw [dite_eq_left]
    · match i with
      | 0 | 1 =>
        by_cases boot : A = .boot <;>
          simp [Branch.Tree.lower,tick,seek,ordinary,boot,emit,meaning,Code.position,Code.meaning]
      | 2 =>
        cases A with
        | pre k | post k =>
          cases k <;> simp [Branch.Tree.lower,tick,seek,probe,emit,meaning,Code.meaning]; rfl
        | _ => simp [Branch.Tree.lower,tick,seek,probe,emit,meaning]
      | i+3 =>
        simp only [Branch.Tree.lower,tick,choose,headOf,commit,reduceCtorEq,decide_false,
          Bool.false_eq_true,ite_false]
        exact ih (idle p) h l _ i d x
    · exact fun _ _ => rfl
  | observe j =>
    rw [step,route.eq_def,send,reference,Transport.realize,Branch.Tree.lower]
    cases n with
    | zero =>
      cases i <;> simp [headOf,tags,front,choose,commit,stopped,tick,seek,emit,meaning]
    | succ n =>
      obtain ⟨e,y⟩ := x
      cases i with
      | zero =>
        by_cases boot : A = .boot <;>
          simp [headOf,tags,front,tick,seek,ordinary,boot,emit,meaning,Code.position,Code.meaning]
      | succ i =>
        erw [tick,seek]
        rcases e with ((z|_)|_)
        · exact ih (z.2.2.2 0,(idle p).2) h l A i (d+1) y
        · simp [headOf,tags,compress,front,choose,commit,stopped,Branch.Tree.lower,tick,
            meaning]; erw [seek]
        · simp [headOf,tags,compress,front,choose,commit,stopped,tick,meaning]; erw [seek]
  | challenge j =>
    rw [step,route,send,fetch]
    dsimp only
    split
    next room =>
      change (h.entries j).length < c at room
      rw [dite_eq_left room]
      rw [choose,commit,reference,Transport.realize]
      have he := issued V h l none x j room
      unfold issue at he
      dsimp only at he
      erw [he]
      exact ih _ _ _ _ _ _ x
    next full =>
      rw [dite_eq_right (show ¬(h.entries j).length < c from full)]
      simp [choose,commit,stopped,meaning,reference,Transport.realize,Branch.Tree.lower,tick,seek]
  | submit j ct => exact request_ok V T g b op ops r a ih h l A i d x j ct

theorem replay_correct (h : History p u c) (l : List (Slot u c)) (A : Pass) (i d : ℕ)
    (x : Physical.Label p w n) :
    meaning V T g b (replay V ops (.inl (r,headOf V h l none x)) A i d) =
      reference V b (execute T g (compile w u ops) (bits r) h) l A i d x := by
  induction ops generalizing r h l A i d n with
  | nil =>
    simp only [replay,meaning,compile,List.map_nil,execute,reference,Transport.realize,
      Branch.Tree.lower,tick,seek]
  | cons op ops ih =>
    rw [replay_cons,compile,List.map_cons,execute,lower,recover_ok]
    apply command_ok
    intro y h l A i d m x
    simp only [next_ok]
    exact ih _ _ _ _ _ _ x

theorem run_correct (A : Pass) (i : ℕ) (x : Physical.Label p w n) :
    meaning V T g b (run V w ops A i (tags n x)) =
      seek 0 (tick ((Transport.realize V (source u c T g ops w) []).lower b) n A i) x :=
  replay_correct V T g b ops (start p w u) Hist.empty [] A i 0 x

theorem run_column (A : Pass) (i : ℕ) (x : Physical.Label p w n) (e : Physical.Entry p w) :
    (meaning V T g b (run V w ops A i (tags n x))).eval e n (EuclideanSpace.single x 1) =
      (tick ((Transport.realize V (source u c T g ops w) []).lower b) n A i).eval e
        (EuclideanSpace.single x 1) := by
  rw [run_correct,eval_seek]
  exact Control.Structural.select_eq e _ x

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (pubs : Fin (users l) → Pub p)

theorem generated_correct (V' : View p (users l) c) (A : Pass) (i : ℕ)
    (x : Physical.Label p (work l) n) :
    meaning V' T g b (run V' (work l) (output a l pubs) A i (tags n x)) =
      seek 0 (tick ((Transport.realize V'
        (Wire.emit g (Parallel.compile ((a.strategy l T).play pubs)) Hist.empty) []).lower b) n A i) x := by
  rw [← generated]
  exact run_correct V' T g b _ _ _ x

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
