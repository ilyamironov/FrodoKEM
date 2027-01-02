import DirectPrinterProduct
import UniformSource

/-! A growing source on n+1 wires. Each group executes a fixed sequence
of local gates or tagged lookups, records a measurement, then applies
a Hadamard conditional on the recorded outcome. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Series
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub


inductive Kind
  | x | had | t | tdg | expand

def Kind.op (p : Profile) : Kind → Source.Opcode p
  | .x => .x
  | .had => .had
  | .t => .t
  | .tdg => .tdg
  | .expand => .expand

def g (s : List Kind) (n : ℕ) := (n+1+(n+1))+(n*(s.length+3+1)+1)+1+1

def clock (s : List Kind) : Repeater (g s) :=
  let one := Repeater.const 1
  let inc := Repeater.size.add one
  (((inc.add inc).add ((Repeater.size.mul (.const (s.length+3+1))).add one)).add one).add one

theorem fixed_time {α : Type} (l : List α) (n k : ℕ) :
    (Gen.fixed l).cost n k = l.length+1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change 1 + (Gen.fixed xs).cost n k = (x :: xs).length + 1
    rw [ih,List.length_cons]; omega

def source (p : Profile) (u : ℕ → ℕ) (s : List Kind) : Source.Family p u (fun n => n) where
  code n _ := Gen.copies n (s.map (Kind.op p) ++ [.observe,.had])
  uniform := by
    let l := s.map (Kind.op p) ++ [.observe,.had]
    let a := (Gen.fixed l).repeatSize
    letI := a.finite
    refine ⟨machine a.code a.start,g s,(clock s).polynomial,?_⟩
    intro n pk
    apply emits
    have load_eq (v : List Bool) : Tape.load v = pos [] v := by cases v <;> rfl
    rw [load_eq]
    have eq : a.cost n (sourceInput pk).length = g s n := by
      change (n+1+(n+1))+(n*((Gen.fixed l).cost n (sourceInput pk).length+1)+1)+1+1 = _
      rw [fixed_time]
      simp only [l,List.length_append,List.length_map,List.length_cons,List.length_nil,g]
    rw [← eq]
    exact a.correct n _ []
  widthGen := unary _
  boundGen := (clock s).unary

theorem source_time (p : Profile) (u : ℕ → ℕ) (s : List Kind) (n : ℕ) :
    (source p u s).uniform.time n = g s n := rfl

theorem source_generated (p : Profile) (u : ℕ → ℕ) (s : List Kind) (n : ℕ)
    (pk : Fin (u n) → Pub p) :
    (source p u s).uniform.machine.emits n (sourceInput pk) (g s n)
      (Gen.copies n (s.map (Kind.op p) ++ [.observe,.had])) :=
  (source p u s).uniform.generates n pk
end
end Frodo.Security.SeedOnly.UniformGate.Direct.Series

namespace Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
open Frodo.KEM (Profile)
noncomputable section
abbrev source (p : Profile) (u : ℕ → ℕ) := Series.source p u [.had]
abbrev g := Series.g [.had]
abbrev clock := Series.clock [.had]
end
end Frodo.Security.SeedOnly.UniformGate.Direct.UniformDemo
