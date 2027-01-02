import ReaderNextCode

/-! Only the first four remaining ticks and the boot/pre-zero/post-zero
tests affect finite control. The complete counters are retained for moves. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

inductive Order (p : Profile)
  | silent
  | send (s : Symbol p)
  | move (advance : Bool) (byTicks : Fin 5) (byRecords : Fin 3)

abbrev Marks := Bool × Bool × Bool

def mark (A : Pass) : Marks :=
  (decide (A = .boot),decide (A = .pre 0),decide (A = .post 0))

def issue (test : Bool) (s : Symbol p) : Order p := if test then .send s else .silent

def probe (v : Marks) (pre post : Symbol p) : Order p :=
  if v.2.1 then .send pre else issue v.2.2 post

def singleTick (v : Marks) (i : Fin 5) (z : Symbol p) : Order p :=
  if i.val = 0 then issue v.1 z else .move false 1 0

def measuring (v : Marks) (i : Fin 5) (t : PairTag p) : Order p :=
  if i.val = 0 then (if t.1.isSome then issue v.1 .observe else .silent)
  else .move false 1 1

def transform (v : Marks) (i : Fin 5) : Order p :=
  match i.val with
  | 0 => issue v.1 .launch
  | 1 => issue v.1 .digest
  | 2 => probe v .lanePre .lanePost
  | _ => .move true 3 0

def submit (v : Marks) (i : Fin 5) (t : PairTag p) (denied : Bool)
    (ct : Source.Cipher p) : Order p :=
  if denied then .move false 0 0 else
  match i.val with
  | 0 => if t.1.isSome then issue v.1 (.select ct) else .silent
  | 1 => match t.1 with
    | some (.selection x) => probe v .requestPre (.response ct x)
    | _ => .silent
  | 2 => match t.1,t.2 with
    | some (.selection _),some _ => issue v.2.2 .saveReply
    | _,_ => .silent
  | 3 => match t.1,t.2 with
    | some (.selection _),some (.reply r) => issue v.2.2 (.restore r)
    | _,_ => .silent
  | _ => .move true 4 2

def dispatch (v : Marks) (i : Fin 5) (f : Fixed p) (op : Source.Opcode p) : Order p :=
  if f.skip then .move false 0 0 else
  match op with
  | .x => singleTick v i .x
  | .cx => singleTick v i .cx
  | .ccx => singleTick v i .ccx
  | .had => singleTick v i .had
  | .t => singleTick v i .t
  | .tdg => singleTick v i .tdg
  | .read a => singleTick v i (.read a)
  | .swap a b => singleTick v i (.swap a b)
  | .expand => singleTick v i .expand
  | .transform => transform v i
  | .observe => measuring v i f.tags
  | .decap ct => submit v i f.tags f.denied ct
  | .submit => submit v i f.tags f.denied (Source.ciphertext f.latch)
  | .load j => if f.reply j then singleTick v i .x else .move false 0 0
  | _ => .move false 0 0

def realize (s : Source.Cursors p w u) (A : Pass) (i : ℕ) : Order p → Pulse.Effect p w u
  | .silent => .inl none
  | .send z => .inl (some (z.code s))
  | .move advance n k =>
      .inr (if advance then Control.Structural.advance A else A,i-n.val,k.val)

variable (s : Source.Cursors p w u) (A : Pass) (i : ℕ)

theorem issue_eq (z : Symbol p) :
    realize s A i (issue (mark A).1 z) = Pulse.ordinary A (z.code s) := by
  by_cases h : A = .boot <;> simp [issue,mark,h,Pulse.ordinary,realize]

theorem later_eq (z : Symbol p) :
    realize s A i (issue (mark A).2.2 z) =
      Pulse.ordinary (Control.Structural.advance A) (z.code s) := by
  rcases A with _|_|(_|j)|(_|j) <;> rfl

theorem probe_eq (z y : Symbol p) :
    realize s A i (probe (mark A) z y) = Pulse.probe A (z.code s) (y.code s) := by
  rcases A with _|_|(_|j)|(_|j) <;> rfl

theorem single_eq (z : Symbol p) :
    realize s A i (singleTick (mark A) (cap 4 i) z) =
      match i with
      | 0 => Pulse.ordinary A (z.code s)
      | j+1 => .inr (A,j,0) := by
  cases i with
  | zero => exact issue_eq s A 0 z
  | succ j =>
    rw [singleTick,ite_eq_right (show (cap 4 (j+1)).val ≠ 0 by simp [cap])]
    rfl

theorem measuring_eq (t : PairTag p) (d : Bool) :
    realize s A i (measuring (mark A) (cap 4 i) t) =
      Pulse.route A i t d (.observe s.target) := by
  cases i with
  | zero =>
    by_cases h : t.1.isSome = true
    · simpa only [measuring,show (cap 4 0).val = 0 from rfl,ite_true,h,Pulse.route,Symbol.code]
        using issue_eq s A 0 .observe
    · simp [measuring,cap,h,Pulse.route,realize]
  | succ j =>
    rw [measuring,ite_eq_right (show (cap 4 (j+1)).val ≠ 0 by simp [cap])]
    rfl

theorem transform_eq (t : PairTag p) (d : Bool) :
    realize s A i (transform (mark A) (cap 4 i)) = Pulse.route A i t d .transform := by
  rcases i with _|(_|(_|(_|j)))
  · exact issue_eq s A 0 .launch
  · exact issue_eq s A 1 .digest
  · exact probe_eq s A 2 .lanePre .lanePost
  · rfl
  · have e : (cap 4 (j.succ.succ.succ.succ)).val = 4 := by simp [cap]
    rw [transform,e]
    rfl

theorem submit_eq (t : PairTag p) (d : Bool) (ct : Source.Cipher p) :
    realize s A i (submit (mark A) (cap 4 i) t d ct) =
      Pulse.route A i t d (.submit s.user ct) := by
  cases d with
  | true => rfl
  | false =>
    rcases i with _|(_|(_|(_|j)))
    · rcases t with ⟨_|x,y⟩
      · rfl
      · exact issue_eq s A 0 (.select ct)
    · rcases t with ⟨_|(_|x|_),y⟩ <;> first | rfl | exact probe_eq s A 1 .requestPre (.response ct x)
    · rcases t with ⟨_|(_|x|_),_|y⟩ <;> first | rfl | exact later_eq s A 2 .saveReply
    · rcases t with ⟨_|(_|x|_),_|(_|_|r)⟩ <;> first | rfl | exact later_eq s A 3 (.restore r)
    · have e : (cap 4 (j.succ.succ.succ.succ)).val = 4 := by simp [cap]
      rw [submit,e]
      rfl

theorem dispatch_eq (op : Source.Opcode p) (z : Key p w u c) :
    realize z.1 A i (dispatch (mark A) (cap 4 i) (fixed z) op) = Pulse.pulse A i op z := by
  unfold dispatch Pulse.pulse Source.Adaptive.dispatch
  simp only [fixed]
  by_cases h : z.1.skip = true
  · simp only [h,ite_true]; rfl
  · have skip : z.1.skip = false := Bool.eq_false_iff.mpr h
    simp only [skip,Bool.false_eq_true,ite_false]
    have one (a : Symbol p) := single_eq z.1 A i a
    cases op with
    | x => cases i <;> exact one .x
    | cx => cases i <;> exact one .cx
    | ccx => cases i <;> exact one .ccx
    | had => cases i <;> exact one .had
    | t => cases i <;> exact one .t
    | tdg => cases i <;> exact one .tdg
    | read a => cases i <;> exact one (.read a)
    | swap a b => cases i <;> exact one (.swap a b)
    | expand => cases i <;> exact one .expand
    | transform => exact transform_eq z.1 A i z.2.2.1 z.2.2.2.2.1
    | observe => exact measuring_eq z.1 A i z.2.2.1 z.2.2.2.2.1
    | decap ct => exact submit_eq z.1 A i z.2.2.1 z.2.2.2.2.1 ct
    | submit => exact submit_eq z.1 A i z.2.2.1 z.2.2.2.2.1 (Source.ciphertext z.1.latch)
    | load j =>
      by_cases e : z.1.reply j = true
      · simp only [e,ite_true]
        cases i <;> exact one .x
      · have off : z.1.reply j = false := Bool.eq_false_iff.mpr e
        simp only [off,Bool.false_eq_true,ite_false]; rfl
    | _ => rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
