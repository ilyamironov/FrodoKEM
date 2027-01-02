import RoutePrintFamily

/-! Two sources on a register growing with n. The second runs one
unguarded opcode for each unary size bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Example
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def empty (p : Profile) (u : ℕ → ℕ) : Source.Family p u (fun n => n) where
  code _ _ := []
  uniform := Physical.Printer.fixed [] _
  widthGen := unary _
  boundGen := Physical.Printer.fixed [true] _

/-- The clock covers stack initialization and cleanup as well as
repetition. The time equals the cost in Gen.repeatSize for a one-tick
body, including the two edge cases of entry and exit. -/
def clock : Repeater (fun n => (n+1+(n+1)) + (n*(1+1)+1) + 1 + 1) :=
  let one := Repeater.const 1
  let inc := Repeater.size.add one
  (((inc.add inc).add ((Repeater.size.mul (one.add one)).add one)).add one).add one

def repeated {p : Profile} (op : Source.Opcode p) (u : ℕ → ℕ) :
    Source.Family p u (fun n => n) where
  code n _ := List.replicate n op
  uniform := by
    let g := (Gen.atom (some op)).repeatSize
    letI := g.finite
    refine ⟨machine g.code g.start,_,clock.polynomial,?_⟩
    intro n pk
    rw [← copies_single n op]
    apply emits
    have home_eq (l : List Bool) : Tape.load l = pos [] l := by cases l <;> rfl
    rw [home_eq]
    exact g.correct n _ []
  widthGen := unary _
  boundGen := clock.unary

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Example
