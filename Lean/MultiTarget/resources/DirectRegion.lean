import DirectPath

/-! A changing set of available record wires. Taking one wire fixes its
value for the remainder of that branch and leaves all earlier bits alone. -/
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

variable {d k : ℕ}

structure Region (f : Fin d → Fin k) where
  put : LogBits d → LogBits k
  point : ∀ h i, put h (f i) = h i
  changeAt : ∀ h i b, Function.update (put h) (f i) b = put (Function.update h i b)

namespace Region
variable {f : Fin (d+1) → Fin k}

def after (a : Region f) (b : Bool) : Region (fun i : Fin d => f i.succ) where
  put h := a.put (Fin.cons b h)
  point h i := (a.point _ _).trans (Fin.cons_succ ..)
  changeAt h i x := by
    rw [a.changeAt]
    congr 1
    funext j
    cases j using Fin.cases with
    | zero => rw [Function.update_of_ne i.succ_ne_zero.symm, Fin.cons_zero, Fin.cons_zero]
    | succ j =>
      by_cases eq : j = i
      · subst j; simp
      · simp [eq]

theorem atHead (a : Region f) (b : Bool) (h : LogBits d) :
    (a.after b).put h (f 0) = b := (a.point _ _).trans (Fin.cons_zero ..)

theorem write (a : Region f) (b c : Bool) (h : LogBits d) :
    Function.update ((a.after b).put h) (f 0) c = (a.after c).put h := by
  simp only [after,a.changeAt]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

theorem inject {g : Fin d → Fin k} (a : Region g) : Function.Injective a.put := by
  intro h l eq
  funext i
  rw [← a.point h i,← a.point l i,eq]

end Region
end
end Frodo.Security.SeedOnly.UniformGate.Direct
