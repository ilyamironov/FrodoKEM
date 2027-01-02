import StructPortRoutePair

/-! Physical layout of the exposed cell, including the scratch
for decoding and the separate XOR destination. -/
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
variable {X R : Type} {q a b : ℕ} {p : Profile} (h : Tape p) (T : Table p)

abbrev wiresUsed (q a b : ℕ) := width (q+2) a b (extra b)

def query (p : Profile) (q a b : ℕ) : List (Op p (wiresUsed q a b)) :=
  Cell.read (bank (q+2) a b) (path (Header p) (q+2) a b (extra b)) (updateOps p (q+2) a b)

variable [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
local notation "DB" => QuantumSparseStorage.Register X R
open QuantumSparseStorage (write SparseKet sparseRead)
variable (q : ℕ) (tag : X → Figure5QuantumCPA.Addr p) (cx : Address X a) (e : R ≃ Word b)
def live (z : Visible X p b) (db : DB) : Register p (wiresUsed q a b) :=
  before (q+2) cx e z.1 (head tag z) (pad z.2.2.2.1 z.2.2.2.2) db

/-- No routing or write hypotheses. All table slots beyond the query
budget are initially blank. The prekey address is staged on the private
port. The same code covers enabled and disabled branches. -/
theorem query_ok (s : State (Register p (wiresUsed q a b)))
    (v : SparseKet X R (Visible X p b))
    (agree : ∀ z (r : DB), r.val.length ≤ q+2 → s (live q tag cx e z r) = v (z,r))
    (z : Visible X p b) (r : DB) (cap : r.val.length ≤ q+1) :
    gate h T (block (query p q a b)) s (live q tag cx e z r) =
      sparseRead (seedPort (h ∘ tag) (paired X p e)) v (z,r) := by
  let ks := fun x => wires (cx.encode x)
  let ts := fun (d : DB) x => packed (q+2) cx (code e) (write d x none)
  refine Cell.read_ok (a:=bank (q+2) a b) (w:=updateOps p (q+2) a b)
    (seedPort (h ∘ tag) (paired X p e)) e q (path (Header p) (q+2) a b (extra b))
    (live q tag cx e) (fun d => showCell tag ks (ts d)) ?_ ?_ ?_ s v agree z r cap
  · intro d bound y i
    exact routing cx e y.1 (head tag y) (pad y.2.2.2.1 y.2.2.2.2) d bound i
  · intro d _ y
    exact layout _ _ _ _ _
  · intro d _
    exact update_ok h T tag ks (ts d) e

theorem query_length (p : Profile) (q a b : ℕ) :
    (query p q a b).length ≤
      156 * routeBudget (q+2) a b + 69*b + BitLinear.gates (p.secBytes*8) + 6 := by
  have m := Cell.read_length (bank (q+2) a b)
    (path (Header p) (q+2) a b (extra b)) (updateOps p (q+2) a b)
  have l : (updateOps p (q+2) a b).length = b + BitLinear.gates (p.secBytes*8) + 4 := by
    simp only [updateOps,prekey,List.length_append,Cell.xor_length,mark,List.length_cons,
      List.length_nil,hash_length]
    omega
  rw [l] at m
  have p1 := (path_budget (Header p) (q+2) a b (extra b) 0).1
  unfold query
  omega

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
