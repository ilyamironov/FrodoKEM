import StructPortRoute

/-! Expose a query cell at arbitrary addresses on every live sparse
input, including the neighbour rows used by the amplitude semantics. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {H X R Z : Type} {q a b c : ℕ} {p : Profile}

def code (e : R ≃ Word b) (x : R) : BitVec b :=
  (BitVec.ofBoolListLE (List.ofFn (Cell.digits (e x)))).cast List.length_ofFn

theorem code_bit (e : R ≃ Word b) (x : R) (i : Fin b) :
    (code e x).getLsbD i = Cell.digits (e x) i := by
  simp only [code,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

theorem code_inj (e : R ≃ Word b) : Function.Injective (code e) := by
  intro x y h
  apply e.injective
  apply Cell.digits_inj
  funext i
  rw [←code_bit,←code_bit,h]

def payload (i : Option (Word b)) : Val b → Bool
  | .inl _ => i.isSome
  | .inr j => Cell.digits (i.getD (zero b)) j

theorem value_eq (e : R ≃ Word b) (i : Option (Word b)) :
    value (code e) (i.map e.symm) = payload i := by
  funext j
  cases i <;> cases j <;> simp [payload,value]
  rename_i y k
  simpa using code_bit e (e.symm y) k

def line (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (i : Option (Word b)) :=
  label r u v (fun _ => false) (Sum.elim (payload i) t)

variable [LinearOrder X] [Fintype X]
local notation "DB" => QuantumSparseStorage.Register X R
open QuantumSparseStorage (write decode SparseKet sparseRead)

def before (m : ℕ) (cx : Address X a) (e : R ≃ Word b) (x : X)
    (r : H) (v : Bits c) (db : DB) :=
  label r (wires (cx.encode x)) v (packed m cx (code e) db) (fun _=>false)

def exposed (m : ℕ) (cx : Address X a) (e : R ≃ Word b) (x : X)
    (r : H) (v : Bits c) (db : DB) :=
  line r (wires (cx.encode x)) v (packed m cx (code e) (write db x none))

theorem routing {h : Tape p} {T : Table p} (cx : Address X a) (e : R ≃ Word b) (x : X)
    (r : Header p) (v : Bits c) (db : DB) (cap : db.val.length ≤ q+1)
    (i : Option (Word b)) :
    Pull h T (Cell.gates (path (Header p) (q+2) a b c))
      (before (q+2) cx e x r v (write db x (i.map e.symm)))
      (exposed (q+2) cx e x r v db i) := by
  intro ψ
  rw [Cell.gates_ok]
  have rev := reverse_correct (q:=q+2) cx (code e) x db (i.map e.symm) (by omega)
  rw [Equiv.symm_apply_eq,value_eq] at rev
  have act := path_action r (wires (cx.encode x)) v
    (packed (q+2) cx (code e) (write db x (i.map e.symm))) (fun _ => false) ψ
  dsimp only at act
  rw [← rev] at act
  exact act

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
