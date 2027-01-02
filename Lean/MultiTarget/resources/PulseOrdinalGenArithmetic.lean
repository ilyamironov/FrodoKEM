import StreamLoops
import RoutePrintClock

/-! Arithmetic of actual unary printers. Each summand returns the
work tape intact. Products iterate the second printer using the first
machine's output as the loop count. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}


structure UnaryPlan (f : ℕ → ℕ) where
  script : ∀ d, Script (fun _ (_ : Unit) => []) d
    (fun n _ _ => List.replicate (f n) true)

namespace UnaryPlan
variable {f g : ℕ → ℕ}

def uniform (x : UnaryPlan f) : Box.Unary f := (x.script 0).uniform

def ofUniform (x : Box.Unary f) : UnaryPlan f where
  script d := (Script.cursor (d:=d) (Counter.unary x 1) [true]).congr
    (by intro n _ _ _; rw [one_mul,copies_single])

def const (k : ℕ) : UnaryPlan (fun _ => k) :=
  ⟨fun _ => Script.fixed (List.replicate k true)⟩

def add (x : UnaryPlan f) (y : UnaryPlan g) : UnaryPlan (fun n => f n + g n) where
  script d := ((x.script d).append (y.script d)).congr
    (fun _ _ _ _ => (List.replicate_add ..).symm)

def mul (x : UnaryPlan f) (y : UnaryPlan g) : UnaryPlan (fun n => f n * g n) where
  script d := (Script.forSize x.uniform (y.script (d+2))).congr (by
    intro n _ ctx _
    rw [Script.iterations_fixed,← copies_single (g n) true,← copies_mul,copies_single])

end UnaryPlan
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
