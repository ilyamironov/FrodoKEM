import Selector.Search
import Mathlib.Data.Fintype.EquivFin

/-! Reindex a finite measurement by the finite ordinal used in the search trace. -/
namespace GHS25.Selector.Search
noncomputable section
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]
variable {β : X → ℝ} {D : ℝ} {g d : ℕ} {s : Frame}

def index (I : Type) [Fintype I] : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm

def branch (next : I → Trace X) := Trace.fork (fun i => next (index I i))

theorem reindex (f : I → ℝ) : l2 (fun i => f (index I i)) = l2 f := by
  unfold l2
  exact congrArg Real.sqrt (Fintype.sum_equiv (index I) _ _ (fun _ => rfl))

theorem Run.observe {next : I → Trace X} {v : I → Frame}
    (mass : s.hit = l2 (fun i => (v i).hit))
    (dist : l2 (fun i => (v i).gap) ≤ s.gap)
    (mark : l2 (fun i => (v i).mark) ≤ s.mark)
    (norm : l2 (fun i => (v i).norm) ≤ s.norm)
    (child : ∀ i, Run β D (next i) g d (v i)) :
    Run β D (branch next) g d s := by
  refine Run.fork (k:=0) (v:=fun i => v (index I i)) ?_ (fun i => child _)
  rw [Nat.cast_zero, zero_mul]
  apply Split.observation
  · exact mass.trans (reindex (fun i => (v i).hit)).symm
  · exact (reindex (fun i => (v i).gap)).trans_le dist
  · exact (reindex (fun i => (v i).mark)).trans_le mark
  · exact (reindex (fun i => (v i).norm)).trans_le norm

theorem Run.extract {next : I → Trace X} {v : I → Frame} (ε T : ℝ)
    (actual dist ref diff : I → ℝ) (nn : ∀ i, 0 ≤ actual i)
    (mass : s.hit = l2 actual) (hDist : l2 dist ≤ s.gap) (hRef : l2 ref ≤ s.norm)
    (hDiff : l2 diff ≤ 2 * √T * √ε * s.norm)
    (hMark : l2 (fun i => (v i).mark) ≤ s.mark)
    (hNorm : l2 (fun i => (v i).norm) ≤ s.norm)
    (audit : ∀ i,
      (∀ c, 0 ≤ c → (v i).hit ≤ (v i).gap + c →
        actual i ≤ dist i + 2 * √ε * ref i + diff i + c) ∨
      (actual i ≤ dist i + diff i + (v i).norm ∧ (v i).mark = (v i).norm))
    (refNN : ∀ i, 0 ≤ ref i)
    (child : ∀ i, Run β (2 * (1 + √T) * √ε) (next i) g d (v i)) :
    Run β (2 * (1 + √T) * √ε) (branch next) g (d+1) s := by
  refine Run.fork (k:=1) (v:=fun i => v (index I i)) ?_ (fun i => child _)
  rw [Nat.cast_one, one_mul]
  exact Split.extraction ε T (fun i => actual (index I i)) (fun i => dist (index I i))
    (fun i => ref (index I i)) (fun i => diff (index I i)) (fun i => nn _)
    (mass.trans (reindex actual).symm) ((reindex _).trans_le hDist)
    ((reindex _).trans_le hRef) ((reindex _).trans_le hDiff)
    ((reindex (fun i => (v i).mark)).trans_le hMark)
    ((reindex (fun i => (v i).norm)).trans_le hNorm) (fun i => audit _) (fun i => refNN _)

end
end GHS25.Selector.Search
