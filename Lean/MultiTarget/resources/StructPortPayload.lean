import StructPortCell
import StructPortTape

/-! A compressed read is a routing permutation followed by the cell
circuit and inverse routing. The interface separates classical routing
and the response permutation from both quantum basis changes. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
open QuantumPuncture QuantumSparseHadamard Structural.Control
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly
open QuantumDecapInstrument.Sequence
open private QuantumDecapInstrument.Sequence.update QuantumDecapInstrument.Sequence.fixed_inv from SecurityProofs.Quantum.DecapCircuit
open private SparseDB.payload_eq from SparseCircuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 410000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {H X R Z : Type} {n b : ℕ} {p : Profile}

def gates (l : List (Local (Header p) n)) : List (Op p n) := l.map Op.localGate

theorem gates_ok (h : Tape p) (T : Table p) (l : List (Local (Header p) n)) :
    gate h T (block (gates l)) = chain l := by
  apply LinearIsometryEquiv.ext
  intro v
  induction l generalizing v with
  | nil => rfl
  | cons g l ih => exact ih _

variable (a : Wires b n)
def lookup (w : List (Op p n)) :=
  gates (decompress (Header p) a) ++ w ++ gates (decompress (Header p) a)

theorem lookup_length (w : List (Op p n)) :
    (lookup a w).length ≤ 68*b+2+w.length := by
  simp only [lookup,List.length_append,gates,List.length_map]
  have := decompress_length (H:=Header p) a
  omega

variable {a} {h : Tape p} {T : Table p} {w : List (Op p n)}
    (P : Port X R Z) (e : R ≃ Word b)

def Writes (h : Tape p) (T : Table p) (w : List (Op p n))
    (E : Z → Option (Word b) → Register p n) : Prop :=
  ∀ z i, MatrixOracle.Fetch.Pull h T w
    (E ((QuantumDecapInstrument.Sequence.update P (i.map e.symm)).symm z) i) (E z i)

theorem lookup_ok {E : Z → Option (Word b) → Register p n}
    (layout : ∀ z, Layout a (E z)) (hw : Writes P e h T w E)
    (s : State (Register p n)) (z : Z) (i : Option (Word b)) :
    gate h T (block (lookup a w)) s (E z i) =
      SparseDB.payload P e (fun y j => s (E y j)) z i := by
  rw [lookup,MatrixOracle.Fetch.chain,MatrixOracle.Fetch.chain,gates_ok,decompress_ok (layout z)]
  have mid (i : Option (Word b)) (s : State (Register p n)) :=
    hw z i s
  simp only [mid,decompress_ok (layout _)]
  rfl

def read (a : Wires b n) (path : List (Local (Header p) n)) (w : List (Op p n)) :=
  gates path ++ lookup a w ++ gates (undo path)

theorem read_length (a : Wires b n) (path : List (Local (Header p) n)) (w : List (Op p n)) :
    (read a path w).length ≤ 2*path.length + 68*b + 2 + w.length := by
  simp only [read,List.length_append,gates,List.length_map,undo,List.length_reverse]
  have := lookup_length a w
  omega

variable [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]
local notation "DB" => QuantumSparseStorage.Register X R
open QuantumSparseStorage (write decode SparseKet sparseRead undo_write sparseRead_at split_workspace)

/-- Routing only has to expose the addressed line for each occupied
database of size at most q+1. Neighbouring inputs may use q+2 slots. -/
theorem read_ok (q : ℕ) (path : List (Local (Header p) n))
    (L : Z → DB → Register p n) (E : DB → Z → Option (Word b) → Register p n)
    (routing : ∀ r : DB, r.val.length ≤ q+1 → ∀ z i,
      MatrixOracle.Fetch.Pull h T (gates path) (L z (write r (P.address z) (i.map e.symm))) (E r z i))
    (layout : ∀ r : DB, r.val.length ≤ q+1 → ∀ z, Layout a (E r z))
    (hw : ∀ r : DB, r.val.length ≤ q+1 → Writes P e h T w (E r))
    (s : State (Register p n)) (v : SparseKet X R Z)
    (agree : ∀ z (r : DB), r.val.length ≤ q+2 → s (L z r) = v (z,r))
    (z : Z) (r : DB) (cap : r.val.length ≤ q+1) :
    gate h T (block (read a path w)) s (L z r) = sparseRead P v (z,r) := by
  let i := decode r (P.address z)
  have back (t : State (Register p n)) :
      gate h T (block (gates (undo path))) t (L z r) = t (E r z (i.map e)) := by
    rw [gates_ok,chain_undo]
    have k := routing r cap z (i.map e) ((chain path).symm t)
    have eq : (i.map e).map e.symm = i := by cases i <;> simp
    rw [gates_ok,LinearIsometryEquiv.apply_symm_apply,eq] at k
    unfold i at k
    have self : write r (P.address z) (decode r (P.address z)) = r := by
      apply QuantumSparseStorage.decode_injective
      rw [QuantumSparseStorage.decode_write,Function.update_eq_self]
    rw [self] at k
    exact k.symm
  rw [read,MatrixOracle.Fetch.chain,back,MatrixOracle.Fetch.chain,lookup_ok P e (layout r cap)
    (hw r cap)]
  have line (y : Z) (j : Option (Word b)) :
      gate h T (block (gates path)) s (E r y j) =
        v (y,write r (P.address y) (j.map e.symm)) :=
    (routing r cap y j s).trans (agree _ _ ((split_workspace ..).trans (by omega)))
  simp only [line]
  rw [SparseDB.payload_eq P e (fun y j => v (y,write r (P.address y) j)),sparseRead_at]
  simp only [QuantumDecapInstrument.Sequence.fixed_inv]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
