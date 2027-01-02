import SynthReaderIndex

/-! Bind the gate reader to generated records. The numeric and literal
projections are checked against the same row and the same gate index.
The default for a missing instruction is fixed by Streaming.Indexed. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}

abbrev Entry (γ : Type) := Instruction γ × List Bool

def Bounded (g : ℕ) (x : Entry γ) :=
  x.1.1 ≤ g ∧ x.1.2.1 ≤ g ∧ x.1.2.2.1 ≤ g ∧
  ((Fintype.equivFin γ) x.1.2.2.2).val ≤ g ∧ x.2.length ≤ g

structure Catalog (γ : Type) [Fintype γ] (m t g : ℕ) where
  rows : Fin m → List (Entry γ)
  length : ∀ i, (rows i).length ≤ t
  fits : t ≤ g
  bounded : ∀ i, ∀ x ∈ rows i, Bounded g x

def fieldBits (x : Entry γ) : ℕ → List Bool
  | 0 => List.replicate x.1.1 true
  | 1 => List.replicate x.1.2.1 true
  | 2 => List.replicate x.1.2.2.1 true
  | 3 => List.replicate ((Fintype.equivFin γ) x.1.2.2.2).val true
  | _ => x.2

theorem fieldBits_le (x : Entry γ) (h : Bounded g x) (r : ℕ) : (fieldBits x r).length ≤ g := by
  unfold fieldBits
  obtain ⟨a,b,c,d,e⟩ := h
  split <;> first | assumption | rwa [List.length_replicate]

namespace Catalog
variable (a : Catalog γ m t g)

def slice (i : Fin m) : ℕ → List Bool
  | 0 => List.replicate (a.rows i).length true
  | k+1 =>
    match (a.rows i)[k/5]? with
    | some x => fieldBits x (k%5)
    | none => []

theorem slice_le (i : Fin m) (k : ℕ) : (a.slice i k).length ≤ g := by
  cases k with
  | zero =>
    rw [slice,List.length_replicate]
    exact (a.length i).trans a.fits
  | succ k =>
    rw [slice]
    by_cases h : k/5 < (a.rows i).length
    · rw [List.getElem?_eq_getElem h]
      exact fieldBits_le _ (a.bounded i _ (List.getElem_mem h)) _
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
      exact Nat.zero_le _

def words (k : Fin (m * (5*t+1))) :=
  let p : Fin m × Fin (5*t+1) := finProdFinEquiv.symm k
  a.slice p.1 p.2.val

def tape := image g a.words

theorem fits_words (k : Fin (m * (5*t+1))) : (a.words k).length ≤ g :=
  a.slice_le _ _

theorem tape_length : a.tape.length = m * (5*t+1) * (g+g) := image_length a.fits_words

theorem count_exact (i : Fin m) :
    numeral a.tape g (base t i.val) = (a.rows i).length := by
  let z : Fin (5*t+1) := ⟨0,by omega⟩
  have h := numeral_image a.fits_words (finProdFinEquiv (i,z))
  rw [words,Equiv.symm_apply_apply] at h
  change numeral a.tape g (0+base t i.val) = (a.slice i 0).length at h
  rw [Nat.zero_add,slice,List.length_replicate] at h
  exact h

theorem word_at (i : Fin m) (j : Fin (a.rows i).length) (r : Fin 5) :
    let z : Fin (5*t+1) := ⟨5*j.val+r.val+1,by have := a.length i; omega⟩
    a.words (finProdFinEquiv (i,z)) = fieldBits ((a.rows i)[j.val]) r.val := by
  intro z
  rw [words,Equiv.symm_apply_apply]
  change a.slice i (5*j.val+r.val+1) = _
  rw [slice,show (5*j.val+r.val)/5 = j.val by omega,
    show (5*j.val+r.val)%5 = r.val by omega,List.getElem?_eq_getElem j.isLt]

theorem number_at (i : Fin m) (j : Fin (a.rows i).length) (r : Fin 5) :
    field a.tape g t i.val j.val r.val = (fieldBits ((a.rows i)[j.val]) r.val).length := by
  let z : Fin (5*t+1) := ⟨5*j.val+r.val+1,by have := a.length i; omega⟩
  have h := numeral_image a.fits_words (finProdFinEquiv (i,z))
  rw [a.word_at i j r] at h
  exact h

theorem literal_at (i : Fin m) (j : Fin (a.rows i).length) :
    fetch a.tape g (loc t i.val j.val 4) = ((a.rows i)[j.val]).2 := by
  let z : Fin (5*t+1) := ⟨5*j.val+4+1,by have := a.length i; omega⟩
  have h := fetch_image a.fits_words (finProdFinEquiv (i,z))
  exact h.trans (a.word_at i j 4)

theorem line_at (zero : γ) (i : Fin m) (j : Fin (a.rows i).length) :
    line zero a.tape g t i.val j.val = ((a.rows i)[j.val]).1 := by
  change (field _ _ _ _ _ (0 : Fin 5).val,field _ _ _ _ _ (1 : Fin 5).val,
    field _ _ _ _ _ (2 : Fin 5).val,decode zero (field _ _ _ _ _ (3 : Fin 5).val)) = _
  rw [a.number_at i j 0,a.number_at i j 1,a.number_at i j 2,a.number_at i j 3]
  generalize (a.rows i)[j.val] = x
  let d := (Fintype.equivFin γ) x.1.2.2.2
  change ((List.replicate x.1.1 true).length,(List.replicate x.1.2.1 true).length,
    (List.replicate x.1.2.2.1 true).length,decode zero (List.replicate d.val true).length) = x.1
  simp only [List.length_replicate,decode,dite_eq_left d.isLt,Fin.eta,d,Equiv.symm_apply_apply]

theorem listing_exact (zero : γ) (i : Fin m) :
    listing zero a.tape g t i.val = (a.rows i).map Prod.fst := by
  rw [listing,a.count_exact i]
  apply List.ext_getElem (by simp)
  intro k h _
  have hk : k < (a.rows i).length := by simpa using h
  rw [List.getElem_ofFn,List.getElem_map]
  exact a.line_at zero i ⟨k,hk⟩

theorem atPos (zero : γ) (i : Fin m) (j n : ℕ) :
    (indexed zero).atPos n a.tape [j,i.val,t,g] =
      (((a.rows i).map Prod.fst)[j]?).getD (0,0,0,zero) := by
  change ((listing zero a.tape g t i.val)[j]?).getD _ = _
  rw [listing_exact]

end Catalog

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
