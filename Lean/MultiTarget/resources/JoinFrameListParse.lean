import AddressFramePrint

/-! Decode a public number of self-delimiting words and leave the
remaining stream untouched. The words can have different lengths. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame
noncomputable section
open AddressWire.Binary.Framing (Symbol bits)
variable {I : Type}

def readMany (one : List Bool → Option (I × List Bool)) :
    ℕ → List Bool → Option (List I × List Bool)
  | 0, r => some ([],r)
  | n+1, r => do
    let (v,r) ← one r
    let (vs,r) ← readMany one n r
    return (v::vs,r)

theorem readMany_ok (one : List Bool → Option (I × List Bool))
    (n : ℕ) (data : Fin n → I) (encode : I → List Symbol)
    (ok : ∀ i r, one ((encode (data i)).flatMap bits ++ r) = some (data i,r))
    (r : List Bool) :
    readMany one n (((List.ofFn data).flatMap encode).flatMap bits ++ r) =
      some (List.ofFn data,r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.flatMap_append,List.append_assoc]
    simp only [readMany,ok,Option.bind_eq_bind,Option.bind_some]
    rw [ih (fun i => data i.succ) (fun i => ok i.succ)]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame
