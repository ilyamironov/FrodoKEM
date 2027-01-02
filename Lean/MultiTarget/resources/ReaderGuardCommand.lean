import ReaderGuardKey
import ReaderGuardFold
import ReaderCellRank
import ReaderCompare

/-! The finite part of a key determines which banks are touched. -/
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
open Source.Adaptive (Command dispatch)
variable {p : Profile} {w u c k : ℕ}

inductive Access (p : Profile)
  | idle
  | transform
  | observe
  | challenge
  | submit (ct : Source.Cipher p)

def access (op : Source.Opcode p) (x : Fixed p) : Access p :=
  if x.skip then .idle else match op with
  | .transform => .transform
  | .observe => .observe
  | .challenge => .challenge
  | .decap ct => .submit ct
  | .submit => .submit (Source.ciphertext x.latch)
  | _ => .idle

def Access.command (i : Fin u) : Access p → Command p w u
  | .idle => .idle
  | .transform => .transform
  | .observe => .observe 0
  | .challenge => .challenge i
  | .submit ct => .submit i ct

def normalize : Command p w u → Command p w u
  | .gate _ | .expand => .idle
  | .observe _ => .observe 0
  | cmd => cmd

theorem dispatch_access (op : Source.Opcode p) (z : Key p w u c) :
    normalize (dispatch z.1 op) = (access op (fixed z)).command z.1.user := by
  by_cases e : z.1.skip
  · simp only [dispatch,access,fixed,e,ite_true]; rfl
  cases op <;> simp only [dispatch,access,fixed,e,Bool.false_eq_true,ite_false] <;> try rfl
  split <;> rfl

def guardAt (z : Key p w u c) (g : Command p w u) :
    Source.Adaptive.Readout.Formula p w u c k :=
  let (r,zero,(t,t'),j,d,a) := z
  Source.Adaptive.Readout.both (.var (.cursor r)) (Source.Adaptive.Readout.both (eqBit (.var (.before 0)) zero)
    (Source.Adaptive.Readout.both (.var (.tag 0 t)) (Source.Adaptive.Readout.both (.var (.tag ⟨1,by omega⟩ t'))
      (Source.Adaptive.Readout.both (countGuard j g) (Source.Adaptive.Readout.both (denyGuard d g)
        (.var (.port (.inl (address j d t g,a)))))))))

theorem guard_access (op : Source.Opcode p) (z : Key p w u c) :
    Source.Adaptive.Readout.guard (k:=k) op z =
      guardAt z ((access op (fixed z)).command z.1.user) := by
  rw [← dispatch_access]
  change guardAt z (dispatch z.1 op) = _
  cases dispatch z.1 op <;> rfl

theorem action_access (op : Source.Opcode p) (z : Key p w u c) :
    Source.Adaptive.Readout.action op z = choose z.2.1 z.2.2.1
      (Source.Adaptive.Readout.decode z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
      ((access op (fixed z)).command z.1.user) := by
  rw [← dispatch_access]
  change choose z.2.1 z.2.2.1 (Source.Adaptive.Readout.decode z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (dispatch z.1 op) = _
  cases dispatch z.1 op <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
