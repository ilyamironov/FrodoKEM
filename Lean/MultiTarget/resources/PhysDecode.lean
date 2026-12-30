import UniformTranslateDecode

/-! # User-independent transcript decoding

The decoder rejects instructions that consult the user index. Moving
that cursor therefore changes neither the decoded gates nor the final
readout position, including when decoding fails. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo.KEM (Profile)
open Source
noncomputable section
variable {p : Profile} {w u : ℕ} [NeZero u]

private def single (r : Cursors p w u) : Cursors p w 1 :=
  ⟨r.target,r.left,r.right,0,r.reply,r.skip,r.latch⟩

private theorem next_single (r : Cursors p w u) (op : Opcode p) :
    Translate.next (single r) op =
      (Translate.next r op).map fun a => (a.1,single a.2) := by
  cases op <;> try rfl
  rw [Translate.next,Translate.next]
  simp only [single]
  rename_i i
  by_cases h : r.reply i = true <;> simp [h]

private theorem decode_single (xs : List (Opcode p)) (r : Cursors p w u) :
    Translate.decode xs r = Translate.decode xs (single r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons op xs ih =>
    rw [Translate.decode,Translate.decode,next_single]
    by_cases skip : r.skip = true
    · rw [ite_eq_left skip,ite_eq_left (show (single r).skip = true from skip)]
      exact ih _
    rw [ite_eq_right skip,ite_eq_right (show (single r).skip ≠ true from skip)]
    cases Translate.next r op with
    | none => rfl
    | some a =>
      obtain ⟨cmd,s⟩ := a
      simp [ih s]

theorem decode_users (xs : List (Source.Opcode p)) (w u : ℕ) [NeZero u] :
    Source.Translate.decode xs (Source.start p w u) =
      Source.Translate.decode xs (Source.start p w 1) :=
  decode_single xs (Source.start p w u)

end
end Frodo.Security.SeedOnly.UniformGate.Physical
