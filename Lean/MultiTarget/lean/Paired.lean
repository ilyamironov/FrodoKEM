import Transport
import Figure5Transfer

/-! In a tagged parallel query, both typed ports of one active lane
preserve the input addresses. Their answers share a single probe. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Games Transport
open Frodo.KEM (Profile)
open scoped Classical
open private Figure5MeasuredMulti.Parallel.lanes Figure5MeasuredMulti.Parallel.lane
  from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000

attribute [local instance] Figure5Profile.finitePub Figure5QuantumCPA.bodyFinite Figure5QuantumCPA.inputFinite
variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]

private theorem lanes_paired (G : G₁ p) (js : List (Fin n))
    (a : Parallel.Seq p W n u) (h : History p u c) (ok : Paired (emit G a h)) :
    Paired (emit G (Figure5MeasuredMulti.Parallel.lanes js a) h) := by
  induction js with
  | nil => exact ok
  | cons j js ih =>
    simp only [Figure5MeasuredMulti.Parallel.lanes,Figure5MeasuredMulti.Parallel.lane,emit]
    exact .gate _ (.lane _ _ (fun _ _ => rfl) ih)

theorem parallel_paired (G : G₁ p) (t : Parallel.Program p W n u) (h : History p u c) :
    Paired (emit G (Parallel.compile t) h) := by
  induction t generalizing h with
  | done | abort => exact .done _
  | gate U _ ih => exact .gate U (ih h)
  | layer s t ih =>
    rw [Parallel.compile,emit]
    exact .gate _ (lanes_paired G _ _ h (ih h))
  | observe p _ ih => exact .observe p (fun o => ih o h)
  | challenge i t ih =>
    rw [Parallel.compile,emit]
    split
    · exact .challenge _ (fun _ => ih _ _)
    · exact .done _
  | decap i ct t ih => exact .decap i ct.1 ct.2 (fun o => ih o h)

end
end Frodo.Security.SeedOnly.Wire
