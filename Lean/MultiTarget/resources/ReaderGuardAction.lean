import ReaderGuardCommand

/-! A transition has a fixed finite shape. The two unbounded arguments
of a fresh record are restored from the key by its two rank counters. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

def widenCut (w : ℕ) : Cut p 0 → Cut p w
  | .reject => .reject
  | .result _ => .result 0
  | .transform => .transform
  | .request t => .request t

def widenMove (w : ℕ) (i : Fin u) (j : Fin c) : Move p 0 1 1 → Move p w u c
  | .halt v => .halt (widenCut w v)
  | .stay y => .stay y
  | .lane => .lane
  | .observe b => .observe b
  | .record _ ct ret => .record (i,j) ct ret
  | .decap v => .decap v

def widenSample (j : Fin c) :
    Source.Adaptive.Readout.Sample p 1 → Source.Adaptive.Readout.Sample p c
  | .no => .no
  | .issue _ ct ret => .issue j ct ret
  | .refusal => .refusal
  | .output a y => .output a y

def narrow (j : Bool) : Option (Fin 1) := if j then some 0 else none

theorem widen_decode [NeZero c] (j : Option (Fin c)) (d : Bool)
    (a : Source.Adaptive.Readout.Data p) :
    widenSample (j.getD 0) (Source.Adaptive.Readout.decode (narrow j.isSome) d a) =
      Source.Adaptive.Readout.decode j d a := by
  cases d <;> cases j <;> rcases a with _|(_|_) <;> rfl

theorem widen_choose (w : ℕ) (i : Fin u) (j : Fin c) (e : Access p) (zero : Bool)
    (t : PairTag p) (v : Source.Adaptive.Readout.Sample p 1) :
    widenMove w i j (choose zero t v (e.command 0)) =
      choose zero t (widenSample j v) (e.command i) := by
  cases e with
  | idle => rfl
  | transform => cases zero <;> rfl
  | observe => rcases t with ⟨_|(_|_|_),_⟩ <;> rfl
  | challenge => cases v <;> rfl
  | submit ct =>
    cases v with
    | output d y =>
      rcases t with ⟨_|(_|_|_),b⟩ <;> try rfl
      cases zero <;> rcases b with _|(_|_|_) <;> rfl
    | _ => rfl

def finiteMove (op : Source.Opcode p) (x : Fixed p) : Move p 0 1 1 :=
  choose x.zero x.tags (Source.Adaptive.Readout.decode (narrow x.someSlot) x.denied x.data)
    ((access op x).command 0)

theorem finiteMove_eq [NeZero c] (op : Source.Opcode p) (z : Key p w u c) :
    widenMove w z.1.user (z.2.2.2.1.getD 0) (finiteMove op (fixed z)) = Source.Adaptive.Readout.action op z := by
  rw [finiteMove,widen_choose,action_access]
  simp only [fixed,widen_decode]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
