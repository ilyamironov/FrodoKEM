import MatRowSlice

/-! XOR a list into consecutive work wires. The last wire is spare so
incrementing the cursor after the final write cannot wrap around. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer
open Simulation UniformCircuit
variable {α : Type} {n : ℕ}
variable {w : ℕ}

def toggleAt (i : Fin (w+1)) (x : Fin (w+1) → Bool) := Function.update x i (!x i)

def put (i : Fin (w+1)) : List Bool → (Fin (w+1) → Bool) → (Fin (w+1) → Bool)
  | [], x => x
  | false :: bs, x => put (i+1) bs x
  | true :: bs, x => toggleAt i (put (i+1) bs x)

theorem get_put (bs : List Bool) (x : Fin (w+1) → Bool) (i j : Fin (w+1))
    (fit : i.val + bs.length ≤ w) :
    put i bs x j = (x j ^^ (if i.val ≤ j.val then bs[j.val-i.val]?.getD false else false)) := by
  induction bs generalizing i with
  | nil => simp [put]
  | cons b bs ih =>
    simp only [List.length_cons] at fit
    have step : (i+1).val = i.val+1 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < w+1),Nat.mod_eq_of_lt (by omega)]
    have recStep := ih (i+1) (by omega)
    rw [step] at recStep
    rcases lt_trichotomy j.val i.val with lo | eq | hi
    · have ne : j ≠ i := fun h => (Nat.ne_of_lt lo) (congrArg Fin.val h)
      cases b <;> simp [put,toggleAt,Function.update_of_ne ne,recStep,
        show ¬i.val ≤ j.val by omega,show ¬i.val+1 ≤ j.val by omega]
    · have hj : j = i := Fin.ext eq
      subst j
      cases b <;> simp [put,toggleAt,recStep]
    · have ne : j ≠ i := fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h.symm)
      have e : j.val-i.val = j.val-(i.val+1)+1 := by omega
      cases b <;> simp [put,toggleAt,Function.update_of_ne ne,recStep,hi.le,e,
        show i.val + 1 ≤ j.val by omega]

theorem put_twice (bs : List Bool) (x : Fin (w+1) → Bool) (i : Fin (w+1))
    (fit : i.val + bs.length ≤ w) : put i bs (put i bs x) = x := by
  funext j
  rw [get_put _ _ _ _ fit,get_put _ _ _ _ fit]
  simp

theorem put_ofFn (x : Fin (w+1) → Bool) (bits : Fin n → Bool) (fit : n ≤ w)
    (j : Fin (w+1)) :
    put 0 (List.ofFn bits) x j =
      (x j ^^ (if h : j.val < n then bits ⟨j.val,h⟩ else false)) := by
  rw [get_put _ _ _ _ (by simpa using fit)]
  by_cases h : j.val < n <;> simp [h]

end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer
