import ReaderObsPrefix
import ReaderObsReindex

/-! Total unary quotient and remainder. There are exactly x / y
positive multiples of y at most x when y is positive. The zero branch
follows Nat.div and Nat.mod, including x % 0 = x. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g : ∀ n, X n → List ℕ → ℕ}

namespace Counter

theorem countInitial (k q : ℕ) (le : q ≤ k) :
    (List.ofFn (fun j : Fin k => if q < j.val+1 then 0 else 1)).sum = q := by
  induction k generalizing q with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ k ih =>
    cases q with
    | zero => simp [List.ofFn_const]
    | succ q =>
      rw [List.ofFn_succ,List.sum_cons]
      simp only [Fin.val_zero,Fin.val_succ,Nat.succ_lt_succ_iff,Nat.not_lt_zero,ite_false]
      rw [ih q (by omega),Nat.add_comm]

theorem countMultiples (x y : ℕ) :
    (if 0 < y then
      (List.ofFn (fun j : Fin x => if x < (j.val+1)*y then 0 else 1)).sum
     else 0) = x / y := by
  by_cases h : 0 < y
  · rw [ite_eq_left h]
    simp only [← Nat.div_lt_iff_lt_mul h]
    exact countInitial x (x/y) (Nat.div_le_self x y)
  · simp [show y = 0 by omega]

def div (a : Counter input d f) (b : Counter input d g) :
    Counter input d (fun n x r => f n x r / g n x r) :=
  let j := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let value := (j.add (Counter.const 1)).mul b.weaken.weaken
  let includeTerm := (Read.lt a.weaken.weaken value).chooseCounter (Counter.const 0) (Counter.const 1)
  ((Read.lt (Counter.const 0) b).chooseCounter (a.sum includeTerm) (Counter.const 0)).congr (by
    intro n x ctx _
    simp only [decide_eq_true_eq]
    exact countMultiples _ _)

def mod (a : Counter input d f) (b : Counter input d g) :
    Counter input d (fun n x r => f n x r % g n x r) :=
  (a.sub (b.mul (a.div b))).congr (fun _ _ _ _ => Nat.mod_eq_sub_mul_div.symm)

end Counter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
