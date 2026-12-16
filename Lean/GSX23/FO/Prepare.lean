import FO.Hadamard
import FO.Xor

/-!
# Uniform XOR scratch from clean qubits

The circuit consists of one ordinary one-qubit Hadamard on each bit.
For the proof we use the action of the tagged reflection on the blank
basis state. Its first Hadamard layer fixes that state, so its second
layer gives exactly the desired action on the all-zero word.
-/

noncomputable section
namespace FO.Prepare

variable {n : ℕ} {W : Type}

/-- A single Hadamard on scratch bit `i`, leaving the workspace untouched. -/
def bitStep (i : Fin n) (u : Vec (Bits n × W)) : Vec (Bits n × W) :=
  fun (r,w) => (Real.sqrt 2)⁻¹ *
    ((if r i then -1 else 1) * u (r,w) + u (Hadamard.flip i r,w))

def run (s : List (Fin n)) (u : Vec (Bits n × W)) : Vec (Bits n × W) :=
  s.foldl (fun v i => bitStep i v) u

def prepare (n : ℕ) : List (Fin n) := (List.finRange n).reverse

theorem prepare_length (n : ℕ) : (prepare n).length = n := by
  simp [prepare]

private def slice (u : Vec (Bits n × W)) (w : W) : Vec (Option (Bits n))
  | none => 0
  | some r => u (r,w)

private def onBlank (a : ℝ) : Vec (Option (Bits n))
  | none => a
  | some _ => 0

private lemma slice_step (i : Fin n) (u : Vec (Bits n × W)) (w : W) :
    slice (bitStep i u) w = Hadamard.had i (slice u w) := by
  funext x
  cases x <;> rfl

private lemma slice_run (s : List (Fin n)) (u : Vec (Bits n × W)) (w : W) :
    slice (run s u) w = Hadamard.run (s.map Hadamard.Gate.had) (slice u w) := by
  induction s generalizing u with
  | nil => rfl
  | cons i s ih =>
    rw [show run (i::s) u = run s (bitStep i u) from rfl, ih, slice_step]
    rfl

private lemma blank_first (s : List (Fin n)) (a : ℝ) :
    Hadamard.run (s.map Hadamard.Gate.had) (onBlank a) = onBlank a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi : Hadamard.had i (onBlank a) = onBlank a := by
      funext x
      cases x <;> simp [Hadamard.had, onBlank]
    change Hadamard.run (s.map Hadamard.Gate.had) (Hadamard.had i (onBlank a)) = _
    rw [hi, ih]

private lemma slice_clean (u : Vec W) (w : W) :
    slice (inject0 (bitsZero n) u) w = Hadamard.toggle (onBlank (u w)) := by
  funext x
  cases x <;> simp [inject0, slice, Hadamard.toggle, onBlank]

/-- Exact preparation with arbitrary amplitudes, including any reference registers. -/
theorem prepare_correct (u : Vec W) :
    run (prepare n) (inject0 (bitsZero n) u) = uniformScratch (K := Bits n) u := by
  funext ⟨r,w⟩
  change slice (run (prepare n) (inject0 (bitsZero n) u)) w (some r) = _
  rw [slice_run, prepare, List.map_reverse, slice_clean]
  have h := Hadamard.run_circuit (ℓ := n) (onBlank (u w))
  have split (s t : List (Hadamard.Gate n)) (v : Vec (Option (Bits n))) :
      Hadamard.run (s ++ t) v = Hadamard.run t (Hadamard.run s v) := List.foldl_append
  have ht (v : Vec (Option (Bits n))) :
      Hadamard.run [.toggle] v = Hadamard.toggle v := rfl
  simp only [Hadamard.circuit, split, blank_first, ht] at h
  rw [h]
  simp [reflectCell, onBlank, tilt, Fintype.sum_option, uniformScratch]

lemma bitStep_twice (i : Fin n) (u : Vec (Bits n × W)) :
    bitStep i (bitStep i u) = u := by
  funext ⟨r,w⟩
  change slice (bitStep i (bitStep i u)) w (some r) = _
  rw [slice_step, slice_step, Hadamard.had_twice]
  rfl

theorem run_reverse (s : List (Fin n)) (u : Vec (Bits n × W)) :
    run s.reverse (run s u) = u := by
  induction s generalizing u with
  | nil => rfl
  | cons i s ih =>
    have app (v : Vec (Bits n × W)) :
        run (s.reverse ++ [i]) v = bitStep i (run s.reverse v) := by
      simp [run]
    rw [List.reverse_cons, app, show run (i::s) u = run s (bitStep i u) from rfl,
      ih, bitStep_twice]

/-- Reversing preparation releases the uniform register cleanly. -/
theorem unprepare_correct (u : Vec W) :
    run (prepare n).reverse (uniformScratch (K := Bits n) u) = inject0 (bitsZero n) u := by
  rw [← prepare_correct, run_reverse]

private lemma bit_pair (i : Fin n) (r : Bits n) (w : W) (u : Vec (Bits n × W)) :
    (bitStep i u (r,w))^2 + (bitStep i u (Hadamard.flip i r,w))^2 =
      (u (r,w))^2 + (u (Hadamard.flip i r,w))^2 := by
  have norm : ((Real.sqrt 2)⁻¹)^2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  cases e : r i <;> simp [bitStep, e, mul_pow, norm] <;> ring

theorem bitStep_iso [Fintype W] (i : Fin n) : Iso (bitStep (W := W) i) := by
  constructor
  · intro u v
    funext ⟨r,w⟩
    simp only [bitStep, Pi.sub_apply]
    ring
  · intro u
    let f : Bits n × W → Bits n × W := fun (r,w) => (Hadamard.flip i r,w)
    have hf : Function.Involutive f := by rintro ⟨r,w⟩; simp [f]
    have shift (v : Vec (Bits n × W)) : (∑ z, (v (f z))^2) = mass v :=
      Equiv.sum_comp (hf.toPerm f) (fun z => (v z)^2)
    have sum (v : Vec (Bits n × W)) :
        (∑ z, ((v z)^2 + (v (f z))^2)) = mass v + mass v := by
      rw [Finset.sum_add_distrib, shift]
      rfl
    have h : mass (bitStep i u) + mass (bitStep i u) = mass u + mass u := by
      rw [← sum, ← sum]
      exact Finset.sum_congr rfl fun z _ => bit_pair i z.1 z.2 u
    linarith only [h]

theorem run_iso [Fintype W] (s : List (Fin n)) : Iso (run (W := W) s) := by
  induction s with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons i s ih => exact ih.comp (bitStep_iso i)

end FO.Prepare
