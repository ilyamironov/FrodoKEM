import SparseRead
import SparseCost

/-! Column action of a single coherent query on bounded seed slots. -/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open QuantumSparseHadamard QuantumPuncture QuantumExtract
open QuantumDecapInstrument.Sequence NormalForm.BitCircuit
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {X R Z : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R] [Fintype Z]
  {a b : ℕ}

/-- The two decompressions enclose one controlled answer permutation. At
an output label the input wire is pulled back by the inverse permutation. -/
def payload (P : Port X R Z) (e : R ≃ Word b) (v : Z → Option (Word b) → ℂ)
    (z : Z) (o : Option (Word b)) : ℂ :=
  decompressBits b (fun i => decompressBits b
    (v ((QuantumDecapInstrument.Sequence.update P (i.map e.symm)).symm z)) i) o

private theorem payload_eq (P : Port X R Z) (e : R ≃ Word b)
    (v : Z → Option R → ℂ) (z : Z) (o : Option R) :
    payload P e (fun w i => v w (i.map e.symm)) z (o.map e) =
      ∑ i, matrixEntry (decompress R) o i *
        ∑ j, matrixEntry (decompress R) i j *
          v ((QuantumDecapInstrument.Sequence.update P i).symm z) j := by
  let row (w : Z) : Cell R := WithLp.toLp 2 (v w)
  let x : Cell R := WithLp.toLp 2 fun i =>
    decompress R (row ((QuantumDecapInstrument.Sequence.update P i).symm z)) i
  have inner (i : Option (Word b)) : decompressBits b
      (fun t => v ((QuantumDecapInstrument.Sequence.update P (i.map e.symm)).symm z) (t.map e.symm)) i =
      x (i.map e.symm) := by
    have h := decompressBits_eq e (row ((QuantumDecapInstrument.Sequence.update P
      (i.map e.symm)).symm z)) (i.map e.symm)
    have cancel : (i.map e.symm).map e = i := by cases i <;> simp
    rw [cancel] at h
    exact h
  unfold payload
  simp only [inner]
  rw [decompressBits_eq e x, matrix_action]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (_ * ·) (matrix_action (decompress R)
    (row ((QuantumDecapInstrument.Sequence.update P i).symm z)) i)

def label (q : ℕ) (cx : Address X a) (e : R ≃ Word b) (r : Register X R) : Banks (q+2) a b :=
  (packed (q+2) cx (code e) r, fun _ => false)

/-- Pull an output index through inverse routing and read the resulting
amplitude slice of the input. The payload and the other wires can be entangled. -/
def slice (q : ℕ) (cx : Address X a) (e : R ≃ Word b) (x : X) (r : Register X R)
    (raw : Z → Banks (q+2) a b → ℂ) (z : Z) (j : Option (Word b)) : ℂ :=
  let route := move (wires (cx.encode x))
  let out := route (label q cx e r)
  raw z (route.symm (out.1,
    Sum.elim (value (code e) (j.map e.symm)) (fun i => out.2 (.inr i))))

/-- No input slot beyond q+2 is used to compute any reachable output
amplitude. One extra slot suffices for a new cell, and one for the inverse
routing formula at a boundary output. -/
theorem query_amplitude (q : ℕ) (cx : Address X a) (e : R ≃ Word b) (P : Port X R Z)
    (v : SparseKet X R Z) (raw : Z → Banks (q+2) a b → ℂ)
    (agree : ∀ z r, r.val.length ≤ q+2 → raw z (label q cx e r) = v (z,r))
    (z : Z) (r : Register X R) (cap : r.val.length ≤ q+1) :
    payload P e (slice q cx e (P.address z) r raw) z ((decode r (P.address z)).map e) =
      sparseRead P v (z,r) := by
  let x := P.address z
  let line (w : Z) (j : Option R) := v (w,write r x j)
  have h : slice q cx e x r raw = (fun w j => line w (j.map e.symm)) := by
    funext w j
    unfold slice label
    dsimp only
    rw [move_correct cx (code e) x r (by omega)]
    change raw w ((move (wires (cx.encode x))).symm (fun _ => false,
      Sum.elim (value (code e) (j.map e.symm))
        (packed (q+2) cx (code e) (write r x none)))) = _
    rw [reverse_correct cx (code e) x r _ (by omega)]
    exact agree _ _ ((split_workspace ..).trans (by omega))
  change payload P e (slice q cx e x r raw) z ((decode r x).map e) = _
  rw [h, payload_eq, sparseRead_at]

/-- The charged physical read realizes the seed-only operator at every
reachable output coordinate. The same result applies to reversePort. -/
theorem query_exact (q : ℕ) (cx : Address X a) (e : R ≃ Word b) (P : Port X R Z)
    (v : SparseKet X R Z) (hv : supported q v) (raw : Z → Banks (q+2) a b → ℂ)
    (agree : ∀ z r, r.val.length ≤ q+2 → raw z (label q cx e r) = v (z,r))
    (address write : ℕ) :
    asTable (sparseRead P v) = Rewind.Frame.gRead P (asTable v) ∧
    supported (q+1) (sparseRead P v) ∧
    (∀ z r, r.val.length ≤ q+1 →
      payload P e (slice q cx e (P.address z) r raw) z ((decode r (P.address z)).map e) =
        sparseRead P v (z,r)) ∧
    ∀ i j, readCharge q a b address write i j ≤ readWork q a b address write :=
  ⟨read_eq P v, sparseRead_supported P v q hv, query_amplitude q cx e P v raw agree,
    readCharge_le q a b address write⟩

end
end Frodo.Security.SeedOnly.SparseDB
