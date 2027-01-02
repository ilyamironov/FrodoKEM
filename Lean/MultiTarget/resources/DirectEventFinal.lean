import DirectEventLayer

/-! The last layer reads one work bit for a final decision. Marked
requests compare against both addresses for every slot. These tests
never enumerate a basis of the working or archival registers. -/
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
open NormalForm.BitCircuit
variable {k d : ℕ}

def original (V : View p u c) (m : Slot u c → Field p)
    (b : Field p) (x : Physical.Label p w n) :=
  let z := Control.visible _ _ n x
  env V m b z.1 (z.2.1.1 0) z.2.1.2.2.2

def slotFormula (j : Slot u c) (z : Labels p) : Formula p w u c 0 :=
  either (match z.derive with
    | none => .bit false
    | some a => .var (.port (.inr (.inl (j,.inl a)))))
    (match z.final with
    | none => .bit false
    | some a => .var (.port (.inr (.inl (j,.inr a)))))

def markFormula (z : Labels p) : Formula p w u c 0 :=
  disj (fun j => slotFormula j z) (slots u c)

def testFormula : Cut p w → Formula p w u c 0
  | .reject => .bit false
  | .result i => both (.var (.port (.inr (.inr (.inr (.inr ()))))))
      (.var (.port (.inr (.inr (.inr (.inl i))))))
  | .transform => anyOf fun t : Flag p =>
      both (.var (.port (.inr (.inr (.inl t))))) (markFormula (labels t))
  | .request z => markFormula z

def terminal (p : Profile) (w u c : ℕ) : Formula p w u c 0 :=
  either (anyOf fun t : Cut p w => both (.var (.halted t)) (testFormula t))
    (both (.var .last) (anyOf fun r : Cursors p w u =>
      both (.var (.cursor r)) (testFormula (.result r.target))))

variable (V : View p u c) (m : Slot u c → Field p) (b : Field p)
    (x : Physical.Label p w n) (s : Status p w u c)

theorem slotFormula_eval (j : Slot u c) (z : Labels p) :
    (slotFormula j z).eval (value (original V m b x) s) = matchAt V m z j := by
  rcases z with ⟨_|a,_|f⟩ <;>
    simp [slotFormula,matchAt,either,Expr.eval,value,original,env]

theorem markFormula_eval (z : Labels p) :
    (markFormula z).eval (value (original V m b x) s) = mark V m z := by
  apply Bool.eq_iff_iff.mpr
  simp only [markFormula,disj_eval,slotFormula_eval,mark,List.any_eq_true]

theorem testFormula_eval (y : Cut p w) :
    (testFormula y).eval (value (original V m b x) s) = result V m b x y := by
  cases y with
  | reject | result => rfl
  | request z => exact markFormula_eval V m b x s z
  | transform =>
    apply Bool.eq_iff_iff.mpr
    rw [testFormula,any_eval]
    simp only [both,Expr.eval,Bool.and_eq_true,markFormula_eval]
    simp [value,original,env,result,evaluate,labels,pair]

theorem terminal_eval :
    (terminal p w u c).eval (value (original V m b x) s) = result V m b x (finish s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [terminal,either,both,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,any_eval,
    testFormula_eval]
  rcases s with ⟨r,s⟩|y
  · by_cases i : s.index = none
    · simp [value,liveBit,finish,i]
    · simp [value,liveBit,finish,i,result,evaluate]
  · simp [value,finalBit,finish]

variable [NeZero u]

def detector (w u c : ℕ) [NeZero u] (ops : List (Opcode p)) :
    Net (Cell p w u c ops.length) Unit :=
  .seq (circuit ops) (.layer (fun _ => terminal p w u c))

theorem detector_eval (ops : List (Opcode p)) :
    (detector w u c ops).eval (value (original V m b x) s) () =
      result V m b x (replay V ops s) := by
  have st : Staged V (original V m b x) := fun _ _ => rfl
  rw [detector,Net.eval,circuit_eval V _ st,Net.eval,terminal_eval,evolve_finish]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
