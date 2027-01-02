import DirectFlow
import DirectPrinterSource

/-! The public source machine emits a stream accepted by the same decoder
as an arbitrary interleaving of work and binary feedback. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open UniformCircuit.Routine
namespace Series

def Kind.command (w : ℕ) : Kind → Command w
  | .x => .action (.flip 0)
  | .had => .action (.had 0)
  | .t => .action (.t 0)
  | .tdg => .action (.tdg 0)
  | .expand => .expand

def prependWork : List Kind → Flow w → Flow w
  | [], a => a
  | j::xs, a => .apply (j.command w) (prependWork xs a)

def cycles (w : ℕ) (s : List Kind) : ℕ → Flow w
  | 0 => .finish 0
  | m+1 => prependWork s (.observe 0 .had (cycles w s m))

@[simp] theorem work_count (s : List Kind) (a : Flow w) :
    (prependWork s a).count = a.count := by
  induction s <;> simp_all [prependWork,Flow.count]

@[simp] theorem work_output (s : List Kind) (a : Flow w) :
    (prependWork s a).output = a.output := by
  induction s <;> simp_all [prependWork,Flow.output]

@[simp] theorem cycles_count (w : ℕ) (s : List Kind) (m : ℕ) : (cycles w s m).count = m := by
  induction m <;> simp_all [cycles,Flow.count]

@[simp] theorem cycles_output (w : ℕ) (s : List Kind) (m : ℕ) : (cycles w s m).output = 0 := by
  induction m <;> simp_all [cycles,Flow.output]

variable [NeZero u]

private theorem work_decode (s : List Kind) (xs : List (Opcode p)) (a : Flow w)
    (h : Flow.decode xs (start p w u) = some a) :
    Flow.decode (s.map (Kind.op p) ++ xs) (start p w u) = some (prependWork s a) := by
  induction s with
  | nil => exact h
  | cons j s ih =>
    rw [List.map_cons,List.cons_append,Flow.decode.eq_def]
    cases j <;> change Option.bind (Flow.decode (s.map (Kind.op p) ++ xs) (start p w u))
      (fun x => some (Flow.apply _ x)) = _ <;> rw [ih] <;> rfl

theorem decoded (p : Profile) (w u : ℕ) [NeZero u] (s : List Kind) (m : ℕ) :
    Flow.decode (Gen.copies m (s.map (Kind.op p) ++ [.observe,.had])) (start p w u) =
      some (cycles w s m) := by
  induction m with
  | zero => simp [Gen.copies,cycles,Flow.decode,start]
  | succ m ih =>
    rw [Gen.copies,List.replicate_succ,List.flatten_cons,List.append_assoc,cycles]
    apply work_decode
    rw [List.cons_append,Flow.decode.eq_def]
    change Option.bind (Flow.decode (Gen.copies m (s.map (Kind.op p) ++ [.observe,.had]))
      (start p w u)) (fun x => some (Flow.observe 0 .had x)) = _
    rw [ih]
    rfl

end Series
end
end Frodo.Security.SeedOnly.UniformGate.Direct
