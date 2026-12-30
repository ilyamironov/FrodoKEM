import SparseTrace
import SparseCost

/-!
# Coherent extraction by a fixed scan

The length of the scan is public. Each position computes one hit bit
and a running prefix bit. A controlled XOR copies the first match into
the result. The scan is reversed to release both temporary bits per row.
-/
namespace Frodo.Security.SeedOnly.SparseDB
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {X R : Type} [LinearOrder X] {a : ℕ}
  (cx : Address X a) (P : X → R → Bool) (test : ℕ)

structure Result (a : ℕ) where
  answer : Val a → Bool
  scratch : List (Bool × Bool)
  work : ℕ

/-- A row test on the two presence flags and the data. It is an external
reversible primitive charged at test per application in either direction. -/
def checkRow (o : Option (Row X R)) : Bool :=
  o.elim false fun r => r.2.elim false (P r.1)

def copyRow (o : Option (Row X R)) (hit prior : Bool)
    (dest : Val a → Bool) : Val a → Bool :=
  fun j => dest j ^^ (hit && !prior && value cx.encode (o.map Prod.fst) j)

/-- Read the next padded slot at each clock cycle. Recompute the predicate
to clear its target after erasing the prefix bit. The two flags start at zero. -/
def sweep : ℕ → List (Row X R) → Bool → (Val a → Bool) → Result a
  | 0, _, _, dest => ⟨dest, [], 0⟩
  | n+1, rows, prior, dest =>
    let hit := checkRow P rows.head?
    let next := prior || hit
    let y := sweep n rows.tail next (copyRow cx rows.head? hit prior dest)
    ⟨y.answer, (hit ^^ checkRow P rows.head?, next ^^ (prior || hit)) :: y.scratch,
      test + 1 + (a+1) + y.work + 1 + test⟩

/-- The slot for none is empty padding. Every other slot stores one row.
This gives a fixed assignment of row positions to input wires. -/
theorem slot_input {b : ℕ} (cy : R → BitVec b) (r : Register X R)
    (m : ℕ) (i : Fin m) (k : Slot a b) :
    packed m cx cy r (i,k) = row cx cy (r.val.drop i.val).head? k := by
  simp [packed]

theorem sweep_cost (m : ℕ) (rows : List (Row X R)) (prior : Bool) (dest : Val a → Bool) :
    let y := sweep cx P test m rows prior dest
    y.scratch = List.replicate m (false,false) ∧ y.work = m*(2*test+a+3) := by
  induction m generalizing rows prior dest with
  | zero => simp [sweep]
  | succ m ih =>
    simp only [sweep, Bool.xor_self, List.replicate_succ, (ih _ _ _).1, (ih _ _ _).2,
      Nat.succ_mul]
    exact ⟨trivial, by omega⟩

theorem sweep_answer (m : ℕ) (rows : List (Row X R)) (cap : rows.length ≤ m)
    (prior : Bool) (dest : Val a → Bool) :
    (sweep cx P test m rows prior dest).answer =
      fun j => dest j ^^ (!prior && value cx.encode (scan P rows) j) := by
  induction m generalizing rows prior dest with
  | zero =>
    have h : rows = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    subst rows
    funext j
    cases j <;> simp [sweep,scan,value]
  | succ m ih =>
    rw [sweep]
    dsimp only
    rw [ih rows.tail (by simp; omega)]
    funext j
    cases rows with
    | nil => cases j <;> simp [checkRow, copyRow, scan, value]
    | cons r rows =>
      obtain ⟨x,y⟩ := r
      cases prior <;> cases hit : y.elim false (P x) <;>
        simp [checkRow, copyRow, scan, hit]

variable [Fintype X] [Fintype R] [Nonempty R]

theorem extraction_exact (q : ℕ) (r : Register X R) (cap : r.val.length ≤ q+2)
    (dest : Val a → Bool) :
    let y := sweep cx P test (q+2) r.val false dest
    y.answer = (fun j => dest j ^^ value cx.encode (selected P (decode r)) j) ∧
    y.scratch = List.replicate (q+2) (false,false) ∧ y.work = extractWork q a test := by
  intro y
  have h := scan_eq P (decode r)
  rw [show encode (decode r) = r from decode_injective (decode_encode _)] at h
  refine ⟨?_, sweep_cost cx P test _ _ _ _⟩
  simp only [y, sweep_answer cx P test _ _ cap, h, Bool.not_false, Bool.true_and]

/-- The clean action is an involution, so the same scan can erase the
record after a controlled operation or reverse a deferred measurement. -/
theorem sweep_twice (q : ℕ) (r : Register X R) (cap : r.val.length ≤ q+2)
    (dest : Val a → Bool) :
    let f := fun y => (sweep cx P test (q+2) r.val false y).answer
    f (f dest) = dest := by
  funext j
  simp only [sweep_answer cx P test _ _ cap, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end
end Frodo.Security.SeedOnly.SparseDB
