import QDispatch

/-! Adaptive instruction lowering. Each transform becomes one digest
gate and a paired seed/final query. Challenge numbers and refusals use
the actual history. The input alphabet contains no continuation trees. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
open Games QuantumDecapInstrument.Sequence
open private Parallel.lane Parallel.lanes from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash from SecurityProofs.Quantum.MeasuredParallel

abbrev Target (p : Profile) (w u c : ℕ) := Frodo.Security.SeedOnly.Wire.Machine p u c (Wires p w)

def send (T : Table p) (g : G₁ p) (r : Command p w u)
    (k : Reply p → History p u c → Target p w u c) (h : History p u c) :
    Target p w u c :=
  match r with
  | .idle => k (idle p) h
  | .gate a => .gate (localGate a) (k (idle p) h)
  | .expand => .gate ((shared p w).run T) (k (idle p) h)
  | .transform =>
    .gate (lane p w).prepare
      (.gate (fixedQuery (QuantumMeasuredParallel.g1 (0 : Fin 1)) g)
        (.pair (QuantumMeasuredParallel.g2 (0 : Fin 1))
          (.final (QuantumMeasuredParallel.finalHash (0 : Fin 1)) (k (idle p) h))))
  | .observe i => .observe (fun z => blank p w (z.2.2.2 i))
      (fun z => k (z.2.2.2 0,(idle p).2) h)
  | .challenge i =>
    if room : (h.entries i).length < c then
      .challenge (i,⟨_,room⟩) fun o =>
        k (false,challengeBits ((o.1,o.2.1),o.2.2)) (h.record i (o.1,o.2.1) room)
    else .done ∅
  | .submit i ct => .decap i ct.1 ct.2 fun z => k (false,decapBits z) h

open Compact
variable [NeZero u]

def execute (T : Table p) (g : G₁ p) :
    List (Layer p w u) → Line p w u → History p u c → Target p w u c
  | [], b, _ => .done (Finset.univ.filter fun z => z.2.2.2 (recover b).target)
  | l::ls, b, h => send T g (dispatch (recover b) l.action) (fun y => execute T g ls (next l.advance b y)) h


private theorem send_ok (T : Table p) (g : G₁ p) (r : Cursors p w u)
    (op : Opcode p) (k : Reply p → Act p w u) (h : History p u c) :
    send T g (dispatch r op) (fun y => Frodo.Security.SeedOnly.Wire.emit g (Parallel.compile (k y))) h =
      Frodo.Security.SeedOnly.Wire.emit g (Parallel.compile (issue T r op k)) h := by
  by_cases sk : r.skip
  · simp only [dispatch,issue,ite_eq_left sk,send]
  have lane_eq : (lane p w).active.toList = [(0 : Fin 1)] := by
    change ({0} : Finset (Fin 1)).toList = _
    simp
  cases op <;> simp only [dispatch,issue,ite_eq_right sk,send,Parallel.compile,lane_eq,
    Parallel.lanes,Parallel.lane,Frodo.Security.SeedOnly.Wire.emit]
  case load i => cases he : r.reply i <;> rfl

theorem execute_eq (T : Table p) (g : G₁ p) (xs : List (Opcode p)) (r : Cursors p w u)
    (h : History p u c) :
    execute T g (compile w u xs) (bits r) h =
      Frodo.Security.SeedOnly.Wire.emit g (Parallel.compile (Source.run T xs r)) h := by
  rw [← drive_eq]
  induction xs generalizing r h with
  | nil => simp only [compile,List.map_nil,execute,recover_ok,drive,Parallel.compile,Frodo.Security.SeedOnly.Wire.emit]
  | cons op xs ih =>
    simp only [compile,List.map_cons,execute,recover_ok,lower,next_ok,drive]
    rw [← send_ok T g r op (fun y => drive T xs (updateState op r y)) h]
    have eq (y : Reply p) :
        execute (c:=c) T g (compile w u xs) (bits (updateState op r y)) =
          Frodo.Security.SeedOnly.Wire.emit g (Parallel.compile (drive T xs (updateState op r y))) :=
      funext (ih _)
    unfold compile at eq
    simp only [eq]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
