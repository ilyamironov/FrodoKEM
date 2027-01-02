import Init

/-!
Fixed-stride binary records for indexed passes. The first half of each
record marks the positions that belong to the binary program. Padding
never reaches the parser. The second half contains the program itself.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader

def mask (g : Nat) (bits : List Bool) :=
  List.replicate bits.length true ++ List.replicate (g - bits.length) false

def record (g : Nat) (bits : List Bool) :=
  mask g bits ++ (bits ++ List.replicate (g - bits.length) false)

def image {m : Nat} (g : Nat) (f : Fin m → List Bool) :=
  (List.ofFn fun i => record g (f i)).flatten

def cell (tape : List Bool) (g i j : Nat) :=
  if tape[i * (g + g) + j]? = some true then
    (tape[i * (g + g) + g + j]?).toList
  else []

def fetch (tape : List Bool) (g i : Nat) :=
  (List.ofFn fun j : Fin g => cell tape g i j.val).flatten

variable {m g : Nat} {f : Fin m → List Bool} {bits : List Bool}

theorem mask_length (h : bits.length ≤ g) : (mask g bits).length = g := by
  simp only [mask, List.length_append, List.length_replicate]
  omega

theorem record_length (h : bits.length ≤ g) : (record g bits).length = g + g := by
  simp only [record, List.length_append, mask_length h, List.length_replicate]
  omega

theorem image_length (h : ∀ i, (f i).length ≤ g) : (image g f).length = m * (g + g) := by
  induction m with
  | zero => simp [image]
  | succ m ih =>
    unfold image
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, record_length (h _),
      Nat.succ_mul, Nat.add_comm]
    exact congrArg (· + (g + g)) (ih (f := fun i => f i.succ) (fun i => h i.succ))

theorem select (h : ∀ i, (f i).length ≤ g) (i : Fin m) :
    ((image g f).drop (i.val * (g + g))).take (g + g) = record g (f i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold image
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.zero_mul, List.drop_zero]
      exact List.take_left' (record_length (h 0))
    | succ i =>
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm (i.val * _), ← List.drop_drop,
        List.drop_left' (record_length (h 0))]
      exact ih (f := fun j => f j.succ) (fun j => h j.succ) i

theorem bit_at (h : ∀ i, (f i).length ≤ g) (i : Fin m) {j : Nat} (hj : j < g + g) :
    (image g f)[i.val * (g + g) + j]? = (record g (f i))[j]? := by
  rw [← select h i, List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem cell_at (h : ∀ i, (f i).length ≤ g) (i : Fin m) (j : Fin g) :
    cell (image g f) g i.val j.val = ((f i)[j.val]?).toList := by
  unfold cell
  rw [bit_at h i (by omega), Nat.add_assoc, bit_at h i (by omega)]
  unfold record
  have hl := mask_length (h i)
  rw [List.getElem?_append_left (by rw [hl]; exact j.isLt),
    List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
  by_cases hj : j.val < (f i).length
  · rw [List.getElem?_append_left hj]
    unfold mask
    rw [List.getElem?_append_left (by simpa using hj), List.getElem?_replicate_of_lt hj, ite_eq_left rfl]
  · unfold mask
    rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate, List.getElem?_replicate_of_lt (by omega),
      ite_eq_right (by decide), List.getElem?_eq_none (by omega)]
    rfl

private theorem collect (h : bits.length ≤ g) :
    (List.ofFn fun j : Fin g => (bits[j.val]?).toList).flatten = bits := by
  induction g generalizing bits with
  | zero => simpa using (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)).symm
  | succ g ih =>
    cases bits with
    | nil => simp
    | cons b bs =>
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_succ]
      rw [ih (bits := bs) (by simp only [List.length_cons] at h; omega)]
      rfl

theorem fetch_image (h : ∀ i, (f i).length ≤ g) (i : Fin m) :
    fetch (image g f) g i.val = f i := by
  unfold fetch
  simp only [cell_at h i]
  exact collect (h i)

end Frodo.Security.SeedOnly.UniformGate.SynthReader
