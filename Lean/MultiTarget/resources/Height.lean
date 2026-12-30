import Figure5Transfer
import Transport

/-!
Bound the number of retained records by measurements in the source and
attempted decapsulations. No restriction on local observations is part of Fits.
-/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti
open Frodo.KEM (Profile)
open scoped Classical
open private Parallel.lanes Parallel.lane from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000

variable {p : Profile} {W : Type} [Fintype W] {u n c : ℕ}
  [LinearOrder (Derive p)]
local notation "Prog" => Parallel.Program p W n u

/-- A source budget, counting only explicit observations along a path. -/
def observes : Prog → ℕ → Prop
  | .done _, _ | .abort, _ => True
  | .gate _ t, b | .layer _ t, b => observes t b
  | .observe _ t, b => 0 < b ∧ ∀ o, observes (t o) (b-1)
  | .challenge _ t, b | .decap _ _ t, b => ∀ o, observes (t o) b

/-- A conservative budget obtained from the tree itself. This also counts
continuations after challenges that would actually exhaust the cap. -/
def observationDepth : Prog → ℕ
  | .done _ | .abort => 0
  | .gate _ t | .layer _ t => observationDepth t
  | .observe _ t => Finset.univ.sup (fun o => observationDepth (t o)) + 1
  | .challenge _ t | .decap _ _ t => Finset.univ.sup (fun o => observationDepth (t o))

theorem observes_of_depth (a : Prog) {b : ℕ} (hb : observationDepth a ≤ b) :
    observes a b := by
  induction a generalizing b with
  | done | abort => trivial
  | gate _ _ ih | layer _ _ ih => exact ih hb
  | observe _ t ih =>
    rw [observationDepth] at hb
    refine ⟨by omega, fun o => ih o ?_⟩
    exact (Finset.le_sup (f := fun o => observationDepth (t o)) (Finset.mem_univ o)).trans
      (by omega)
  | challenge _ t ih | decap _ _ t ih =>
    rw [observationDepth] at hb
    exact fun o => ih o ((Finset.le_sup (f := fun o => observationDepth (t o))
      (Finset.mem_univ o)).trans hb)

variable (G : G₁ p)

private theorem lanes_height (js : List (Fin n)) (a : Parallel.Seq p W n u)
    (h : History p u c) :
    Transport.height (emit G (Parallel.lanes js a) h) = Transport.height (emit G a h) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [Parallel.lanes, Parallel.lane, emit, Transport.height, ih]

theorem records (a : Prog) (h : History p u c) (D Q d b : ℕ)
    (hf : Parallel.Fits a D Q d) (ho : observes a b) :
    Transport.height (emit G (Parallel.compile a) h) ≤ b + 2 * d := by
  induction a generalizing h D Q d b with
  | done | abort => exact Nat.zero_le _
  | gate _ t ih => exact ih h D Q d b hf ho
  | layer s t ih =>
    rw [Parallel.compile,emit,Transport.height,lanes_height]
    exact ih h _ _ d b hf.2.2 ho
  | observe L t ih =>
    rw [Parallel.compile,emit,Transport.height]
    have hb : b-1 + 2*d + 1 ≤ b + 2*d := by have := ho.1; omega
    exact le_trans (Nat.add_le_add_right (Finset.sup_le fun o _ =>
      ih o h D Q d (b-1) (hf o) (ho.2 o)) 1) hb
  | challenge i t ih =>
    rw [Parallel.compile,emit]
    split
    · rw [Transport.height]
      exact Finset.sup_le fun o _ => ih _ _ D Q d b (hf _) (ho _)
    · exact Nat.zero_le _
  | decap i ct t ih =>
    rw [Parallel.compile,emit,Transport.height]
    have hd : b + 2*(d-1) + 2 ≤ b + 2*d := by have := hf.1; omega
    exact le_trans (Nat.add_le_add_right (Finset.sup_le fun o _ =>
      ih o h D Q (d-1) b (hf.2 o) (ho o)) 2) hd

def silent : ℕ → Prog
  | 0 => .abort
  | b+1 => .observe id fun _ => silent b

/-- Even with all three budgets zero, the literal compiler can retain
arbitrarily many records. This says nothing about an optimized circuit. -/
theorem zero_queries [Nonempty (Parallel.Work p W n)] (b : ℕ) (h : History p u c) :
    Parallel.Fits (silent b : Prog) 0 0 0 ∧
    Transport.height (emit G (Parallel.compile (silent b : Prog)) h) = b := by
  induction b with
  | zero => exact ⟨trivial,rfl⟩
  | succ b ih =>
    refine ⟨fun _ => ih.1, ?_⟩
    simp only [silent,Parallel.compile,emit,Transport.height,ih.2]
    rw [Finset.sup_const Finset.univ_nonempty]

end
end Frodo.Security.SeedOnly.Wire
