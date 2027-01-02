import DispatchAdaptiveMeaning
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

theorem stopped (y : Cut p w) (A : Pass) (i d : ℕ) :
    replay V ops (.inr y) A i d = none := by cases ops <;> rfl

def step (s : Head p u c) (A : Pass) (i d : ℕ) (cmd : Command p w u) : Output p w u :=
  match route A i (front s) (refused s cmd) cmd with
  | .inl v => emit d v
  | .inr (B,j,k) =>
    replay V ops (commit op r s (choose (decide (s.index = some 0)) (front s)
      (fetch V s cmd) cmd)) B j (d+k)

theorem replay_cons (s : Head p u c) (A : Pass) (i d : ℕ) :
    replay V (op::ops) (.inl (r,s)) A i d = step V op ops r s A i d (dispatch r op) := by
  simp only [replay,pulse,key,step,advance,action,sample_exact]
  cases route A i (front s) (refused s (dispatch r op)) (dispatch r op) <;> rfl

def Continues (a : Reply p → History p u c → Target p w u c) : Prop :=
  ∀ (y : Reply p) (h : History p u c) (l : List (Slot u c)) (A : Pass) (i d : ℕ)
    {m : ℕ} (x : Physical.Label p w m),
    meaning V T g b (replay V ops (.inl (updateState op r y, headOf V h l none x)) A i d) =
      reference V b (a y h) l A i d x

theorem gate_ok (A : Pass) (U : Unitary (Physical.Base p w)) (k : Code p w u)
    (d : ℕ) (x : Physical.Label p w n)
    (e : k.meaning V T g b (k.position d) = .work U) :
    meaning V T g b (emit d (if A = .boot then some k else none)) =
      seek d (if A = .boot then .work U else .nop) x := by
  split <;> simp only [emit,Option.map_some,Option.map_none,meaning,seek,e]

open private Branch.request from BranchLower

theorem request_ok (a : Reply p → History p u c → Target p w u c)
    (ih : Continues V T g b op ops r a)
    (h : History p u c) (l : List (Slot u c)) (A : Pass) (i d : ℕ)
    (x : Physical.Label p w n) (j : Fin u) (ct : Cipher p) :
    meaning V T g b (step V op ops r (headOf V h l none x) A i d (.submit j ct)) =
      reference V b (.decap j ct.1 ct.2 fun z => a (false,decapBits z) h) l A i d x := by
  rw [step,reference,Transport.realize]
  have eq : refused (w:=w) (headOf V h l none x) (.submit j ct) = denied V l j ct := rfl
  rw [route,eq]
  by_cases stop : denied V l j ct = true
  · rw [ite_eq_left stop,ite_eq_left ((denied_iff V l j ct).mp stop)]
    have fetch_eq : fetch V (headOf V h l none x) (.submit (w:=w) j ct) = .refusal := by
      rw [fetch,ite_eq_left (show (headOf V h l none x).blocked j ct = true from stop)]
    simp only [fetch_eq,choose,commit]
    exact ih _ _ _ _ _ _ x
  rw [ite_eq_right stop,ite_eq_right (mt (denied_iff V l j ct).mpr stop)]
  rw [fetch,ite_eq_right (show ¬(headOf V h l none x).blocked j ct = true from stop)]
  cases n with
  | zero =>
    match i with
    | 0 | 1 | 2 | 3 | _+4 =>
      simp [request,headOf,tags,front,choose,commit,stopped,Branch.Tree.lower,tick,seek,emit,meaning]
  | succ n =>
    obtain ⟨e,y⟩ := x
    cases i with
    | zero =>
      by_cases boot : A = .boot <;>
        simp [request,headOf,tags,front,Branch.Tree.lower,tick,seek,ordinary,boot,emit,meaning,
          Code.position,Code.meaning]
    | succ i =>
      erw [Branch.Tree.lower,tick,seek]
      rcases e with ((z|a')|t)
      · match i with
        | 0 | 1 | 2 | _+3 =>
          simp [request,headOf,tags,compress,front,choose,commit,stopped,Branch.Tree.lower,tick,
            emit,meaning]; erw [seek]
      · dsimp only
        erw [Branch.Tree.lower.eq_def]
        dsimp only
        cases i with
        | zero =>
          cases A with
          | pre k | post k =>
            cases k <;> simp [request,headOf,tags,compress,front,probe,tick,emit,meaning,
              Code.meaning,Branch.request] <;> erw [seek]
          | _ => simp [request,headOf,tags,compress,front,probe,tick,emit,meaning]; erw [seek]
        | succ i =>
          rw [tick]
          cases n with
          | zero =>
            match i with
            | 0 | 1 | _+2 =>
              simp [request,headOf,tags,compress,front,choose,commit,stopped,tick,seek,emit,meaning]
          | succ n =>
            obtain ⟨e,z⟩ := y
            cases i with
            | zero =>
              by_cases boot : Control.Structural.advance A = .boot <;>
                simp [request,headOf,tags,compress,front,tick,seek,ordinary,boot,emit,meaning,
                  Code.position,Code.meaning]
            | succ i =>
              erw [tick,seek]
              rcases e with (ee|t)
              · rcases ee with (_|_) <;> cases i <;>
                  simp [request,headOf,tags,compress,front,choose,commit,stopped,tick,emit,
                    meaning] <;> erw [seek]
              · cases i with
                | zero =>
                  by_cases boot : Control.Structural.advance A = .boot <;>
                    simp [request,headOf,tags,compress,front,tick,ordinary,boot,emit,meaning,
                      Code.position,Code.meaning] <;> erw [seek]
                | succ i =>
                  simp only [request,headOf,tags,compress,front,List.head?_cons,List.tail_cons,
                    choose,commit,tick]
                  exact ih (false,decapBits (some t)) h l _ i (d+2) z
      · match i with
        | 0 | 1 | 2 | _+3 =>
          simp [request,headOf,tags,compress,front,choose,commit,stopped,tick,emit,meaning]; erw [seek]
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
