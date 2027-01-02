import BitCopy

/-! Retrieving an arbitrary fixed-width field from the serialized bank. -/
namespace Frodo.Security.Simulation.UniformCircuit.Serial.Bank

theorem take_field {u : ℕ} (k : ℕ) (keys : Fin u → List Bool)
    (bound : ∀ i, (keys i).length = k) (i : Fin u) :
    ((List.ofFn keys).flatten.drop (i.val*k)).take k = keys i := by
  induction u with
  | zero => exact Fin.elim0 i
  | succ u ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,List.drop_zero]
      rw [List.take_append_of_le_length (bound 0).symm.le,← bound 0,List.take_length]
    · rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop,← bound 0,List.drop_left,bound]
      exact ih (fun i => keys i.succ) (fun i => bound _) j

end Frodo.Security.Simulation.UniformCircuit.Serial.Bank
