import LaneBankHash
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Bank
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open Physical.HeaderGate (Along concat_gate)
open Structural.Control StructPort
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n : ℕ}

open StructPort.Route (ext bank output path extra wiresUsed)
open QuantumSparseStorage.SlotGates (routeBudget)

/-- The only nonlocal sequence in the query is a controlled private call.
    Keep all local gates on each side in their original order. -/
def first (p : Profile) (q a b : ℕ) : List (Local (Header p) (wiresUsed q a b)) :=
  let slots := q+2
  let answer := output slots a b
  path (Header p) slots a b (extra b) ++ Cell.decompress (Header p) (bank slots a b) ++
    ((List.finRange b).map (fun j =>
      .ccx answer.control ((bank slots a b).bit j) (answer.dst j))) ++
    [.ccx (ext slots a b 1) (bank slots a b).flag (ext slots a b 2)]

def last (p : Profile) (q a b : ℕ) : List (Local (Header p) (wiresUsed q a b)) :=
  let slots := q+2
  [.ccx (ext slots a b 1) (bank slots a b).flag (ext slots a b 2)] ++
    Cell.decompress (Header p) (bank slots a b) ++ undo (path (Header p) slots a b (extra b))

def code (p : Profile) (q a b : ℕ) : List (Op p (wiresUsed q a b + 2)) :=
  Cell.gates (compileAll (first p q a b)) ++ ask p (ext (q+2) a b 2) ++
    Cell.gates (compileAll (last p q a b))

theorem decompose (p : Profile) (q a b : ℕ) :
    StructPort.Route.query p q a b =
    Cell.gates (first p q a b) ++ askHash p (ext (q+2) a b 2) ++ Cell.gates (last p q a b) := by
  simp only [StructPort.Route.query,Cell.read,Cell.lookup,StructPort.Route.updateOps,
    StructPort.Route.prekey,StructPort.Route.mark,Cell.controlledXor,Cell.bitOps,
    first,last,Cell.gates,List.map_append,List.map_cons,List.map_nil,List.map_map,List.append_assoc]
  rfl

theorem along (h : Tape p) (T : Table p) (q a b : ℕ) (e : Bool) :
    Along (tag e false)
      (if e then gate h T (block (StructPort.Route.query p q a b)) else LinearIsometryEquiv.refl ℂ _)
      (gate h T (block (code p q a b))) := by
  rw [decompose,code,concat_gate,concat_gate,concat_gate,concat_gate,
    Cell.gates_ok,Cell.gates_ok,Cell.gates_ok,Cell.gates_ok]
  have s := ((all_ok e (first p q a b)).then_gate
    (ask_along h T e (ext (q+2) a b 2))).then_gate (all_ok e (last p q a b))
  cases e <;> exact s

private theorem weight_local (gs : List (Local (Header p) n)) (v x : ℕ) :
    (block (Cell.gates gs)).weighted v x 0 = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact (congrArg (0 + ·) ih).trans (Nat.zero_add _)

theorem weighted (p : Profile) (q a b v x : ℕ) :
    (block (code p q a b)).weighted v x 0 = 2*v := by
  rw [code,Placement.cat_calls,Placement.cat_calls,weight_local,weight_local,ask_weighted,
    zero_add,add_zero]

theorem length_le (p : Profile) (q a b : ℕ) :
    (code p q a b).length ≤ 15*(156*routeBudget (q+2) a b + 69*b + BitLinear.gates (p.secBytes*8) + 6) := by
  have r := StructPort.Route.query_length p q a b
  rw [decompose] at r
  have u := compileAll_len (first p q a b)
  have v := compileAll_len (last p q a b)
  simp only [code,ask,Cell.gates,List.length_append,List.length_cons,List.length_nil,
    List.length_map,hash_length] at r ⊢
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Bank
