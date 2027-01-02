import SynthReaderPrint

/-! Row zero supplies the six cursor literals. Every ordinary row
starts one row later, including when there are no ordinary rows at all. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}


def templates (zero : γ) (f : ℕ → List Bool) (addr slots : ℕ) :=
  List.ofFn fun j : Fin 6 => (((addr,slots,0,zero) : Instruction γ), f j.val)

namespace Catalog
variable (a : Catalog γ m t g) (zero : γ) (f : ℕ → List Bool)
    (hz : Fintype.card γ ≤ g) (hf : ∀ i, (f i).length ≤ g) (addr : ℕ) (ha : addr ≤ g+6)

def extend (hz : Fintype.card γ ≤ g) (hf : ∀ i, (f i).length ≤ g)
    (addr : ℕ) (ha : addr ≤ g+6) :
    Catalog γ (m+1) (t+6) (g+6) where
  rows := Fin.cases (templates zero f addr (t+6)) a.rows
  length i := by
    cases i using Fin.cases with
    | zero => simp [templates]
    | succ j => exact (a.length j).trans (Nat.le_add_right _ _)
  fits := Nat.add_le_add_right a.fits _
  bounded i x h := by
    cases i using Fin.cases with
    | zero =>
      change x ∈ templates zero f addr (t+6) at h
      rw [templates,List.mem_ofFn] at h
      obtain ⟨j,rfl⟩ := h
      exact ⟨ha,Nat.add_le_add_right a.fits _,Nat.zero_le _,
        ((Fintype.equivFin γ zero).isLt.le.trans hz).trans (Nat.le_add_right _ _),
        (hf _).trans (Nat.le_add_right _ _)⟩
    | succ i =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := a.bounded i x h
      exact ⟨h₁.trans (Nat.le_add_right _ _),h₂.trans (Nat.le_add_right _ _),
        h₃.trans (Nat.le_add_right _ _),h₄.trans (Nat.le_add_right _ _),h₅.trans (Nat.le_add_right _ _)⟩

theorem metadata :
    let x := (a.extend zero f hz hf addr ha).tape
    numeral x (g+6) 1 = addr ∧ numeral x (g+6) 2 = t+6 := by
  let bank := a.extend zero f hz hf addr ha
  let j : Fin (bank.rows 0).length := ⟨0,by simp [bank,extend,templates]⟩
  have fst := bank.number_at 0 j 0
  have snd := bank.number_at 0 j 1
  have h : (bank.rows 0)[j.val] = ((addr,t+6,0,zero),f 0) := by
    change ((templates zero f addr (t+6))[0]'(by simp [templates])) = _
    simp only [templates,List.getElem_ofFn]
  rw [h] at fst snd
  change numeral bank.tape (g+6) (1+(5*(t+6)+1)*0) = (List.replicate addr true).length at fst
  change numeral bank.tape (g+6) (2+(5*(t+6)+1)*0) = (List.replicate (t+6) true).length at snd
  simp only [Nat.mul_zero,Nat.add_zero,List.length_replicate] at fst snd
  exact ⟨fst,snd⟩

theorem template_at (i : ℕ) (hi : i < 6) :
    template (a.extend zero f hz hf addr ha).tape (g+6) (t+6) i = f i := by
  have h : i < ((a.extend zero f hz hf addr ha).rows 0).length := by simpa [extend,templates] using hi
  refine ((a.extend zero f hz hf addr ha).literal_at 0 ⟨i,h⟩).trans ?_
  change ((templates zero f addr (t+6))[i]).2 = _
  simp only [templates,List.getElem_ofFn]

theorem spell_at (move : γ → Bool) (x : Entry γ) :
    spell move (template (a.extend zero f hz hf addr ha).tape (g+6) (t+6)) x.1 x.2 =
      spell move f x.1 x.2 := by
  unfold spell cursor
  rw [a.template_at zero f hz hf addr ha 0 (by decide),a.template_at zero f hz hf addr ha 1 (by decide),
    a.template_at zero f hz hf addr ha 2 (by decide),a.template_at zero f hz hf addr ha 3 (by decide)]

theorem extended_output (move : γ → Bool) (i : Fin m) :
    output zero move (a.extend zero f hz hf addr ha).tape (g+6) (t+6) i.succ.val =
      f 4 ++ ((a.rows i).flatMap fun x => spell move f x.1 x.2) ++ (f 0 ++ f 5 ++ f 0) := by
  rw [output_eq]
  simp only [a.template_at zero f hz hf addr ha 4 (by decide),a.template_at zero f hz hf addr ha 0 (by decide),
    a.template_at zero f hz hf addr ha 5 (by decide),a.spell_at zero f hz hf addr ha]
  rfl

private theorem drop_image_eq {N g : ℕ} {f h : Fin N → List Bool}
    (hf : ∀ i, (f i).length ≤ g) (hh : ∀ i, (h i).length ≤ g) (k : ℕ)
    (eq : ∀ i, k ≤ i.val → f i = h i) :
    (image g f).drop (k*(g+g)) = (image g h).drop (k*(g+g)) := by
  induction k generalizing N with
  | zero => rw [show f = h from funext (fun i => eq i (Nat.zero_le _))]
  | succ k ih =>
    cases N with
    | zero => simp [image]
    | succ N =>
      unfold image
      rw [List.ofFn_succ,List.ofFn_succ (f:=fun i => record g (h i)),
        List.flatten_cons,List.flatten_cons,Nat.succ_mul,Nat.add_comm (k*_),
        ← List.drop_drop,List.drop_left' (record_length (hf 0)),← List.drop_drop,
        List.drop_left' (record_length (hh 0))]
      exact ih (f := fun i => f i.succ) (h := fun i => h i.succ)
        (fun i => hf i.succ) (fun i => hh i.succ) (fun i le => eq i.succ (Nat.succ_le_succ le))

/-- Changing the requested row leaves the complete program suffix intact. -/
theorem same_program (b : ℕ) (hb : b ≤ g+6) :
    let header := (5*(t+6)+1)*((g+6)+(g+6))
    (a.extend zero f hz hf addr ha).tape.drop header =
      (a.extend zero f hz hf b hb).tape.drop header := by
  intro header
  apply drop_image_eq (a.extend zero f hz hf addr ha).fits_words
    (a.extend zero f hz hf b hb).fits_words
  intro i
  obtain ⟨⟨row,col⟩,rfl⟩ :=
    (finProdFinEquiv (m := m+1) (n := 5*(t+6)+1)).surjective i
  intro hi
  rw [words,words,Equiv.symm_apply_apply]
  cases row using Fin.cases with
  | zero =>
    change 5*(t+6)+1 ≤ col.val + (5*(t+6)+1)*0 at hi
    omega
  | succ j =>
    change (a.extend zero f hz hf addr ha).slice j.succ col.val =
      (a.extend zero f hz hf b hb).slice j.succ col.val
    generalize col.val = l
    cases l <;> rfl

end Catalog

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
