import Figure5Transfer

/-! The parallel-to-sequential compiler forwards each active lane exactly
once to each of the pair and final ports. Issuance consumes a fresh slot
of the named user, tracked separately from the public query counters. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA Figure5MeasuredMulti Games
open Frodo.KEM (Profile)
open scoped Classical
open private Figure5MeasuredMulti.Parallel.lanes Figure5MeasuredMulti.Parallel.lane
  from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000

attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite
variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]

private theorem lanes_count (G : G₁ p) (js : List (Fin n))
    (a : Parallel.Seq p W n u) (h : History p u c) (l : Finset (GHS5.Slot u c))
    (q d : ℕ) (ok : Bounded (emit G a h) l q q d) :
    Bounded (emit G (Figure5MeasuredMulti.Parallel.lanes js a) h) l (q+js.length) (q+js.length) d := by
  induction js with
  | nil => simpa only [Figure5MeasuredMulti.Parallel.lanes,List.length_nil,Nat.add_zero] using ok
  | cons j js ih =>
    simp only [Figure5MeasuredMulti.Parallel.lanes,Figure5MeasuredMulti.Parallel.lane,emit,Bounded,List.length_cons,
      ← Nat.add_assoc,Nat.add_sub_cancel]
    exact ⟨by omega,by omega,ih⟩

private def Available (h : History p u c) (l : Finset (GHS5.Slot u c)) : Prop :=
  ∀ i (k : Fin c), (h.entries i).length ≤ k.val → (i,k) ∈ l

private theorem after_record {h : History p u c} {l : Finset (GHS5.Slot u c)}
    (ok : Available h l) (i : Fin u) (ct : Figure5MeasuredCCA.Cipher p)
    (room : (h.entries i).length < c) :
    Available (h.record i ct room) (l.erase (i,⟨(h.entries i).length,room⟩)) := by
  intro j k later
  by_cases e : j=i
  · subst j
    rw [Hist.record_self,List.length_cons] at later
    apply Finset.mem_erase.mpr
    refine ⟨?_,ok i k (by omega)⟩
    intro eq
    have same := congrArg (fun s : GHS5.Slot u c => s.2.val) eq
    change k.val = (h.entries i).length at same
    omega
  · rw [Hist.record_other _ _ _ _ _ e] at later
    exact Finset.mem_erase.mpr ⟨fun eq => e (congrArg Prod.fst eq),ok j k later⟩

private theorem emit_fits (G : G₁ p) (t : Parallel.Program p W n u)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d) (h : History p u c)
    (l : Finset (GHS5.Slot u c)) (ok : Available h l) :
    Bounded (emit G (Parallel.compile t) h) l Q Q d := by
  induction t generalizing D Q d h l with
  | done | abort => trivial
  | gate _ _ ih => exact ih D Q d fit h l ok
  | layer s t ih =>
    obtain ⟨_,le,tail⟩ := fit
    have lanes := lanes_count G s.active.toList (Parallel.compile t) h l _ d
      (ih (D-1) (Q-s.active.card) d tail h l ok)
    rw [Finset.length_toList,Nat.sub_add_cancel le] at lanes
    exact lanes
  | observe _ _ ih => exact fun o => ih o D Q d (fit o) h l ok
  | challenge i t ih =>
    rw [Parallel.compile,emit]
    split
    next room =>
      exact ⟨ok i _ le_rfl,fun o => ih _ D Q d (fit _) _ _ (after_record ok i _ room)⟩
    · trivial
  | decap i ct t ih =>
    exact ⟨fit.1,fun o => ih o D Q (d-1) (fit.2 o) h l ok⟩

/-- One public pair query and one final query per active lane suffice.
All successful challenge requests use distinct named slots. -/
theorem parallel_bound (cfg : Config p u c) (t : Parallel.Program p W n u)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d) :
    Bounded (emit cfg.g (Parallel.compile t) (Hist.empty : History p u c))
      Finset.univ Q Q d :=
  emit_fits cfg.g t D Q d fit _ _ (fun _ _ _ => Finset.mem_univ _)

end
end Frodo.Security.SeedOnly.Wire
