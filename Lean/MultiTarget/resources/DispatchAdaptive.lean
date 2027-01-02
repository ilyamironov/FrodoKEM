import DirectEventRun
import StructSelect
import DirectEventSubmit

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

deriving instance Fintype for Local

/-- A primitive and its operands. A transform is a pair of ordinary gates
followed by the fused query. The request path uses two different records. -/
inductive Code (p : Profile) (w u : ℕ)
  | gate (l : Local (Frame p) (w+1))
  | expand
  | launch
  | digest
  | lanePre
  | lanePost
  | observe (i : Fin (w+1))
  | select (j : Fin u) (ct : Cipher p)
  | requestPre
  | response (j : Fin u) (ct : Cipher p) (x : Option (Derive p))
  | saveReply
  | restore (r : Field p)
  deriving Fintype

abbrev Output (p : Profile) (w u : ℕ) := Option (Code p w u × ℕ)
abbrev Effect (p : Profile) (w u : ℕ) := Option (Code p w u) ⊕ (Pass × ℕ × ℕ)

def Code.position (d : ℕ) : Code p w u → ℕ
  | .observe _ | .select _ _ => d
  | .saveReply => d+1
  | _ => 0

def emit (d : ℕ) (v : Option (Code p w u)) : Output p w u :=
  v.map fun k => (k,k.position d)

def ordinary (A : Pass) (v : Code p w u) : Effect p w u :=
  .inl (if A = .boot then some v else none)

def probe (A : Pass) (pre post : Code p w u) : Effect p w u :=
  match A with
  | .pre 0 => .inl (some pre)
  | .post 0 => .inl (some post)
  | _ => .inl none

def request (A : Pass) (j : Fin u) (ct : Cipher p) (t : PairTag p) :
    ℕ → Effect p w u
  | 0 => if t.1.isSome then ordinary A (.select j ct) else .inl none
  | 1 => match t.1 with
    | some (.selection x) => probe A .requestPre (.response j ct x)
    | _ => .inl none
  | 2 => match t.1,t.2 with
    | some (.selection _),some _ => ordinary (Control.Structural.advance A) .saveReply
    | _,_ => .inl none
  | 3 => match t.1,t.2 with
    | some (.selection _),some (.reply r) => ordinary (Control.Structural.advance A) (.restore r)
    | _,_ => .inl none
  | i+4 => .inr (Control.Structural.advance A,i,2)

def route (A : Pass) (i : ℕ) (t : PairTag p) (denied : Bool) : Command p w u → Effect p w u
  | .idle | .challenge _ => .inr (A,i,0)
  | .gate l => match i with
    | 0 => ordinary A (.gate l)
    | j+1 => .inr (A,j,0)
  | .expand => match i with
    | 0 => ordinary A .expand
    | j+1 => .inr (A,j,0)
  | .transform => match i with
    | 0 => ordinary A .launch
    | 1 => ordinary A .digest
    | 2 => probe A .lanePre .lanePost
    | j+3 => .inr (Control.Structural.advance A,j,0)
  | .observe j => match i with
    | 0 => if t.1.isSome then ordinary A (.observe j) else .inl none
    | k+1 => .inr (A,k,1)
  | .submit j ct => if denied then .inr (A,i,0) else request A j ct t i

def pulse (A : Pass) (i : ℕ) (op : Opcode p) (z : Key p w u c) : Effect p w u :=
  route A i z.2.2.1 z.2.2.2.2.1 (dispatch z.1 op)

variable [NeZero u] (V : View p u c)

def replay : List (Opcode p) → Status p w u c → Pass → ℕ → ℕ → Output p w u
  | [], _, _, _, _ => none
  | _::_, .inr _, _, _, _ => none
  | op::ops, .inl (r,s), A, i, d =>
    match pulse A i op (key V op r s) with
    | .inl v => emit d v
    | .inr (B,j,k) => replay ops (advance V op (.inl (r,s))) B j (d+k)

def run (w : ℕ) (ops : List (Opcode p)) (A : Pass) (i : ℕ) (xs : List (Tag p)) : Output p w u :=
  replay V ops (initial p w u c none xs) A i 0

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
