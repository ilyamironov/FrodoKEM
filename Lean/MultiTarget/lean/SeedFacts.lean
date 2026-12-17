import SeedGeneral

/-! The physical interaction is a subprobability experiment on every incoming branch. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

variable (T : Tables u D M S C M) (pk : Fin u → D) (salt : GHS5.Slot u c → S)
  (m : GHS5.Slot u c → M) (r : GHS5.Slot u c → R) (keys : GHS5.Slot u c → M) (enc : D → M → R → C)

theorem empty_unit {X : Type} [Fintype X] (ψ : State Z) (unit : ‖ψ‖ = 1) :
    ‖(emptyInit ψ : Ket X R Z)‖ = 1 := emptyInit_unit ψ unit

theorem swapped_prob (a : Code u c D M S R C M Z) (l : History u C S) (v : Ket (D × M × S) R Z) :
    0 ≤ swapped T pk salt m r keys enc a l v ∧ swapped T pk salt m r keys enc a l v ≤ ‖v‖^2 := by
  induction a generalizing l v with
  | done E =>
    rw [swapped]
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  | gate U a ih => simpa only [swapped, compute_size] using ih l (compute U v)
  | pair p a ih =>
    simpa only [swapped, LinearIsometryEquiv.norm_map] using
      ih l (Rewind.Frame.gRead (seedPort T.pre p) v)
  | final p a ih =>
    simpa only [swapped, compute_size] using ih l (compute (fixedQuery p T.final) v)
  | observe p a ih =>
    rw [swapped]
    exact ⟨sum_nonneg fun i _ => (ih i l _).1,
      (sum_le_sum fun i _ => (ih i l (Measured.visible p v i)).2).trans_eq (visible_size ..)⟩
  | challenge j a ih =>
    rw [swapped]; have h :=
      ih (enc (pk j.1) (m j) (r j),salt j,keys j) ((j.1,enc (pk j.1) (m j) (r j),salt j)::l)
        (frame (pk j.1,m j,salt j) (r j) v)
    exact ⟨h.1, h.2.trans_eq (congrArg (·^2) ((frame (pk j.1,m j,salt j) (r j)).norm_map v))⟩
  | decap i ct s a ih =>
    rw [swapped]
    split
    · exact ih none l v
    · let p := fun zd : Z × DB (D × M × S) R => QuantumExtract.extraction (fibers enc (pk i) ct s) zd.2
      have h (x) := ih (some (response T pk i ct s x)) l (part p x v)
      exact ⟨sum_nonneg fun x _ => (h x).1, (sum_le_sum fun x _ => (h x).2).trans_eq (part_mass p v)⟩

end
end Frodo.Security.SeedOnly
