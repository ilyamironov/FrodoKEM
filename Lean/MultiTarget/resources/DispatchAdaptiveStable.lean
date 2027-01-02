import DispatchAdaptiveStep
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

def Code.writes : Code p w u → Prop
  | .observe _ | .select _ _ | .saveReply => True
  | _ => False

/-- A selected write is determined by the prefix strictly before its destination. -/
def Safe (d : ℕ) (f : List (Tag p) → Output p w u) : Prop :=
  ∀ xs k r, k.writes → f xs = some (k,r) → d ≤ r ∧
    ∀ ys, xs.length = ys.length → xs.take (r-d) = ys.take (r-d) → f ys = some (k,r)

theorem Safe.pop {d : ℕ} {f : List (Tag p) → Output p w u} (nil : f [] = none)
    (cons : ∀ t, Safe (d+1) (fun xs => f (t::xs))) : Safe d f := by
  rintro (_|⟨t,xs⟩) k r w hit
  · simp [nil] at hit
  obtain ⟨le,same⟩ := cons t xs k r w hit
  refine ⟨by omega,?_⟩
  rintro (_|⟨u,ys⟩) len eq
  · simp at len
  rw [show r-d = (r-(d+1))+1 by omega,List.take_succ_cons,List.take_succ_cons] at eq
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  exact same ys (by simpa using len) e

theorem safe_none (d : ℕ) : Safe (p:=p) (w:=w) (u:=u) d (fun _ => none) := by
  intro _ _ _ _ h; cases h

theorem safe_work (d : ℕ) (v : Code p w u) (a : ℕ) (h : ¬v.writes) :
    Safe d (fun _ => (some (v,a) : Output p w u)) := by
  intro xs k r w hit
  cases hit
  contradiction

theorem safe_save (d : ℕ) (v : Code p w u) :
    Safe d (fun xs => if xs.head?.isSome then some (v,d) else none) := by
  rintro (_|⟨t,xs⟩) k r w hit
  · cases hit
  simp at hit
  obtain ⟨rfl,rfl⟩ := hit
  refine ⟨le_rfl,?_⟩
  rintro (_|⟨a,ys⟩) len e
  · simp at len
  · rfl

variable [LinearOrder (Derive p)] [NeZero u] (V : View p u c) (op : Opcode p) (ops : List (Opcode p))

def Good (ops : List (Opcode p)) (w : ℕ) :=
  ∀ (r : Cursors p w u) (s : Head p u c) (A : Pass) (i d : ℕ),
    Safe d (fun xs => replay V ops (.inl (r,{s with log := xs})) A i d)

theorem safe_step (ih : Good V ops w) (r : Cursors p w u) (s : Head p u c)
    (A : Pass) (i d : ℕ) (cmd : Command p w u) :
    Safe d (fun xs => step V op ops r {s with log := xs} A i d cmd) := by
  cases cmd with
  | idle => exact ih _ s _ _ _
  | gate z | expand =>
    cases i
    · by_cases b : A = .boot
      · simp only [step,route,ordinary,b,ite_true,emit,Option.map_some]
        apply safe_work; simp [Code.writes]
      · simp [step,route,ordinary,b,emit]; exact safe_none d
    · exact ih _ s _ _ _
  | transform =>
    match i with
    | 0 | 1 =>
      by_cases b : A = .boot
      · simp only [step,route,ordinary,b,ite_true,emit,Option.map_some]
        apply safe_work; simp [Code.writes]
      · simp [step,route,ordinary,b,emit]; exact safe_none d
    | 2 =>
      cases A with
      | pre k | post k =>
        cases k
        · apply safe_work; simp [Code.writes]
        · exact safe_none d
      | _ => exact safe_none d
    | i+3 =>
      by_cases e : s.index = some 0
      · simp [step,route,choose,commit,e,stopped]; exact safe_none d
      · simp [step,route,choose,commit,e]
        exact ih _ (after s s.log) _ _ _
  | observe j =>
    cases i with
    | zero =>
      by_cases b : A = .boot
      · subst A
        convert safe_save (u:=u) (p:=p) d (.observe j) using 1
        funext xs; cases xs <;> rfl
      · simp [step,route,ordinary,front,emit,b]; exact safe_none d
    | succ i =>
      apply Safe.pop
      · exact stopped V ops _ _ _ _
      intro t
      cases t with
      | bit v => exact ih _ s _ _ _
      | _ => simp [step,route,front,choose,commit,stopped]; exact safe_none _
  | challenge j =>
    by_cases e : s.count j < c
    · simp only [step,route,fetch,dite_eq_left e,choose,commit]
      let v : Slot u c := (j,⟨s.count j,e⟩)
      convert ih (updateState op r (false,challengeBits ((V.body v,V.salt v),V.ret v))) (issue V s j e) A i d using 1
      funext xs; rfl
    · simp [step,route,fetch,e,choose,commit,stopped]; exact safe_none d
  | submit j ct =>
    by_cases stop : s.blocked j ct = true
    · simp only [step,route,refused,fetch,stop,ite_true,choose,commit]; exact ih _ s _ _ _
    simp only [step,route,refused,fetch,stop,front]
    match i with
    | 0 =>
      by_cases b : A = .boot
      · subst A
        convert safe_save (w:=w) d (.select j ct) using 1
        funext xs; cases xs <;> rfl
      · simp [request,ordinary,emit,b]; exact safe_none d
    | 1 =>
      apply Safe.pop
      · rfl
      intro t
      cases t with
      | selection x =>
        cases A with
        | pre k | post k =>
          cases k
          · apply safe_work; simp [Code.writes]
          · exact safe_none _
        | _ => exact safe_none _
      | _ => exact safe_none _
    | 2 =>
      apply Safe.pop
      · rfl
      intro t
      cases t with
      | selection x =>
        by_cases b : Control.Structural.advance A = .boot
        · convert safe_save (w:=w) (p:=p) (u:=u) (d+1) .saveReply using 1
          funext xs; cases xs <;> simp [request,ordinary,b,emit,Code.position]
        · simp only [request,List.head?_cons,List.tail_cons,ordinary,ite_eq_right b]
          convert safe_none (p:=p) (w:=w) (u:=u) (d+1) using 1
          funext xs; cases xs <;> rfl
      | _ => exact safe_none _
    | 3 =>
      apply Safe.pop
      · rfl
      intro t
      cases t with
      | selection x =>
        apply Safe.pop
        · rfl
        intro a
        cases a with
        | reply z =>
          by_cases b : Control.Structural.advance A = .boot
          · simp [request,ordinary,b,emit]; apply safe_work; simp [Code.writes]
          · simp [request,ordinary,b,emit]; exact safe_none _
        | _ => exact safe_none _
      | _ => exact safe_none _
    | i+4 =>
      apply Safe.pop
      · simp [request,choose,commit,stopped]
      intro t
      cases t with
      | selection x =>
        by_cases e : s.index = some 0
        · simp [request,choose,commit,e,stopped]; exact safe_none _
        apply Safe.pop
        · simp [request,choose,commit,e,stopped]
        intro a
        cases a with
        | reply z => simp [request,choose,commit,e]; exact ih _ (after s s.log) _ _ _
        | _ => simp [request,choose,commit,e,stopped]; exact safe_none _
      | _ => simp [request,choose,commit,stopped]; exact safe_none _

theorem good (w : ℕ) : Good V ops w := by
  induction ops with
  | nil => intro _ _ _ _ d; exact safe_none d
  | cons op ops ih =>
    intro r s A i d
    simp only [replay_cons]
    exact safe_step V op ops ih r s A i d _

theorem safe_run (w : ℕ) (A : Pass) (i : ℕ) : Safe 0 (run V w ops A i) :=
  good V ops w (start p w u) ⟨fun _ => 0,fun _ _ => false,none,[]⟩ A i 0

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
