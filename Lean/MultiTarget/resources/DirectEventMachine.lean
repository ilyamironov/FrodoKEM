import DirectEventScan
import QLower

/-! Choose a readout by running the measured source's straight-line
controller on the recorded outcomes. Each layer looks at the next one or
two records. A transform consumes a probe only, while a refused request
consumes neither a probe nor a record. -/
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

/-- Records only need a single bit of an observed frame. -/
inductive Tag (p : Profile)
  | bit (v : Bool)
  | selection (a : Option (Derive p))
  | reply (a : Field p)
  deriving Fintype

def compress : Physical.Entry p w → Tag p
  | .inl (.inl z) => .bit (z.2.2.2 0)
  | .inl (.inr x) => .selection x
  | .inr k => .reply k

def tags : (n : ℕ) → Physical.Label p w n → List (Tag p)
  | 0, _ => []
  | n+1, x => compress x.1 :: tags n x.2

theorem tags_length (x : Physical.Label p w n) : (tags n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih x.2)

/-- The choice of test is independent of the visible working state and
the challenge message tape. -/
inductive Cut (p : Profile) (w : ℕ)
  | reject
  | result (i : Fin (w+1))
  | transform
  | request (z : Labels p)

structure Head (p : Profile) (u c : ℕ) where
  count : Fin u → ℕ
  blocked : Fin u → Cipher p → Bool
  index : Option ℕ
  log : List (Tag p)

variable (V : View p u c)

def deniedFor (l : List (Slot u c)) : Fin u → Cipher p → Bool := denied V l

def headOf (h : History p u c) (l : List (Slot u c)) (index : Option ℕ)
    (x : Physical.Label p w n) : Head p u c :=
  ⟨fun i => (h.entries i).length,deniedFor V l,index,tags n x⟩

def issue (s : Head p u c) (i : Fin u) (room : s.count i < c) : Head p u c :=
  let j : Slot u c := (i,⟨_,room⟩)
  ⟨fun a => if a = i then s.count i + 1 else s.count a,
    fun a ct => decide ((i,V.body j,V.salt j) = (a,ct.1,ct.2)) || s.blocked a ct,
    s.index,s.log⟩

def after (s : Head p u c) (xs : List (Tag p)) : Head p u c :=
  {s with index := s.index.map Nat.pred, log := xs}

abbrev Continue (p : Profile) (w u c : ℕ) :=
  Reply p → Head p u c → Cut p w

def resume (s : Head p u c) (k : Continue p w u c) : List (Tag p) → Cut p w
  | .reply z :: xs => k (false,decapBits (some z)) (after s xs)
  | _ => .reject

def submit (s : Head p u c) (k : Continue p w u c) (i : Fin u) (ct : Cipher p) : Cut p w :=
  if s.blocked i ct then k (false,decapBits none) s
  else match s.log with
  | .selection x :: xs =>
    if s.index = some 0 then
      .request (Ports.replyLabels V.tables.pre (V.pk i) ct.1 ct.2 (V.tables.fallback i) x)
    else resume s k xs
  | _ => .reject

def visit (s : Head p u c) (k : Continue p w u c) : Command p w u → Cut p w
  | .idle | .gate _ | .expand => k (idle p) s
  | .transform =>
    if s.index = some 0 then .transform else k (idle p) (after s s.log)
  | .observe _ =>
    match s.log with
    | .bit v :: xs => k (v,(idle p).2) {s with log := xs}
    | _ => .reject
  | .challenge i =>
    if room : s.count i < c then
      let j : Slot u c := (i,⟨_,room⟩)
      k (false,challengeBits ((V.body j,V.salt j),V.ret j)) (issue V s i room)
    else .reject
  | .submit i ct => submit V s k i ct

variable [NeZero u]

def scan : List (Layer p w u) → Line p w u → Head p u c → Cut p w
  | [], b, s => if s.index = none then .result (recover b).target else .reject
  | l::ls, b, s => visit V s (fun y => scan ls (next l.advance b y))
      (dispatch (recover b) l.action)

def evaluate (m : Slot u c → Field p) (blank : Field p) (free : Field p)
    (a : Figure5QuantumCPA.Addr p) (work : Bits (w+1)) : Cut p w → Bool
  | .reject => false
  | .result i => decide (free = blank) && work i
  | .transform => mark V m (laneLabels a)
  | .request z => mark V m z

def result (m : Slot u c → Field p) (b : Field p) (x : Physical.Label p w n) (r : Cut p w) :=
  let z := Control.visible _ _ n x
  evaluate V m b z.1 (z.2.1.1 0) z.2.1.2.2.2 r

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
