import DirectEventMachine

/-! Separate a finite instruction table from large, mutable banks.
A row uses only the selected user's counter or refusal bit, at most two
tags, a zero test on the probe counter, and a single fetched value.
The row does not contain a table of histories or quantum labels. -/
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

/-- The current record stream supplies at most two constructors. -/
abbrev PairTag (p : Profile) := Option (Tag p) × Option (Tag p)

def front (s : Head p u c) : PairTag p := (s.log.head?,s.log.tail.head?)

/-- The request signal carries the receiver's digest and the exact
selected final suffix. The source may supply an arbitrary dirty token. -/
inductive Sample (p : Profile) (c : ℕ)
  | no
  | issue (j : Fin c) (ct : Cipher p) (ret : Field p)
  | refusal
  | output (d suffix : Field p)
  deriving Fintype

def fetch (V : View p u c) (s : Head p u c) : Command p w u → Sample p c
  | .challenge i =>
    if room : s.count i < c then
      let j : Slot u c := (i,⟨_,room⟩)
      .issue j.2 (V.body j,V.salt j) (V.ret j)
    else .no
  | .submit i ct =>
    if s.blocked i ct then .refusal else
      match s.log.head? with
      | some (.selection x) =>
        let t := (x.map (fun a => V.tables.pre (V.pk i,a.2.1,ct.2))).getD (V.tables.fallback i)
        .output (V.pk i) t
      | _ => .no
  | _ => .no

/-- Six possible effects on the retained state. -/
inductive Move (p : Profile) (w u c : ℕ)
  | halt (cut : Cut p w)
  | stay (y : Reply p)
  | lane
  | observe (v : Bool)
  | record (j : Slot u c) (ct : Cipher p) (ret : Field p)
  | decap (v : Field p)

def applyMove (s : Head p u c) (k : Continue p w u c) : Move p w u c → Cut p w
  | .halt x => x
  | .stay y => k y s
  | .lane => k (idle p) (after s s.log)
  | .observe v => k (v,(idle p).2) {s with log := s.log.tail}
  | .record j ct ret =>
    k (false,challengeBits (ct,ret))
      {s with
        count := fun a => if a = j.1 then j.2.val + 1 else s.count a
        blocked := fun a z => decide ((j.1,ct.1,ct.2) = (a,z.1,z.2)) || s.blocked a z}
  | .decap v => k (false,decapBits (some v)) (after s s.log.tail.tail)

def choose (zero : Bool) (t : PairTag p) (z : Sample p c) : Command p w u → Move p w u c
  | .idle | .gate _ | .expand => .stay (idle p)
  | .transform => if zero then .halt .transform else .lane
  | .observe _ =>
    match t.1 with
    | some (.bit v) => .observe v
    | _ => .halt .reject
  | .challenge i =>
    match z with
    | .issue j ct ret => .record (i,j) ct ret
    | _ => .halt .reject
  | .submit _ ct =>
    match z with
    | .refusal => .stay (false,decapBits none)
    | .output d y =>
      match t.1 with
      | some (.selection x) =>
        if zero then
          .halt (.request ⟨x.map (fun a => (d,a.2.1,ct.2)),some (ct.1,ct.2,y)⟩)
        else
          match t.2 with
          | some (.reply v) => .decap v
          | _ => .halt .reject
      | _ => .halt .reject
    | _ => .halt .reject

theorem moves (V : View p u c) (s : Head p u c) (k : Continue p w u c) (cmd : Command p w u) :
    applyMove s k (choose (decide (s.index = some 0)) (front s) (fetch V s cmd) cmd) =
      visit V s k cmd := by
  cases cmd with
  | idle | gate | expand => rfl
  | transform =>
    by_cases e : s.index = some 0 <;> simp [visit,choose,e,applyMove]
  | observe j =>
    cases e : s.log with
    | nil => simp [visit,choose,front,e,applyMove]
    | cons t ts => cases t <;> simp [visit,choose,front,e,applyMove]
  | challenge j =>
    by_cases room : s.count j < c
    · simp only [visit,fetch,dite_eq_left room,choose,applyMove,issue]
    · simp [visit,fetch,room,choose,applyMove]
  | submit j ct =>
    by_cases blocked : s.blocked j ct = true
    · simp [fetch,visit,submit,blocked,choose,applyMove]
    cases e : s.log with
    | nil => simp [visit,submit,fetch,choose,blocked,e,applyMove]
    | cons t ts =>
      cases t with
      | bit | reply => simp [visit,submit,fetch,choose,blocked,e,applyMove]
      | selection x =>
        by_cases hit : s.index = some 0
        · simp [visit,submit,fetch,choose,front,blocked,e,hit,applyMove,Ports.replyLabels]
        cases ts with
        | nil => simp [visit,submit,fetch,choose,front,blocked,e,hit,applyMove,resume]
        | cons t ts => cases t <;> simp [visit,submit,fetch,choose,front,blocked,e,hit,applyMove,resume]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
