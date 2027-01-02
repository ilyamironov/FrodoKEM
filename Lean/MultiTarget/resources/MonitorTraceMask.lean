import MonitorTrace
import MonitorLayout

/-! The initialization trace toggles precisely the set bits of the
source header. It leaves every other wire in the common register alone. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
open Frodo.KEM (Profile)
open Free.Compact.Routing (pattern)
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 420000

private theorem flips_list {n w x : ℕ} (hx : x+n ≤ w) (r : Bits (w+1))
    (js : List (Fin n)) (nd : js.Nodup) (j : Fin n) :
    flips w x (js.map Fin.val) r (wire w (x+j.val)) =
      (r (wire w (x+j.val)) ^^ decide (j ∈ js)) := by
  induction js with
  | nil => simp [flips]
  | cons a js ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,flips,List.foldr_cons,← flips,Local.flip]
    by_cases he : j = a
    · subst j
      rw [Function.update_self,ih nd]
      simp [notin]
    · have apart : wire w (x+j.val) ≠ wire w (x+a.val) := by
        intro e
        have eq := congrArg Fin.val e
        rw [wire_val (show x+j.val < w by omega),wire_val (show x+a.val < w by omega)] at eq
        exact he (Fin.ext (Nat.add_left_cancel eq))
      rw [Function.update_of_ne apart,ih nd]
      simp [he]

theorem flips_inside (p : Profile) {w x : ℕ} (hx : x+portWidth p ≤ w)
    (r : Bits (w+1)) (j : Fin (portWidth p)) :
    flips w x (pattern p) r (wire w (x+j.val)) =
      (r (wire w (x+j.val)) ^^ portCode p (initial p 0).1 j) := by
  have nd : (Shadow.Print.setBits p).reverse.Nodup :=
    List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
  rw [pattern,flips_list hx r _ nd]
  simp [Shadow.Print.setBits]

theorem flips_outside (p : Profile) {w x : ℕ} (r : Bits (w+1)) (i : Fin (w+1))
    (off : ∀ j : Fin (portWidth p), wire w (x+j.val) ≠ i) :
    flips w x (pattern p) r i = r i := by
  unfold pattern
  generalize (Shadow.Print.setBits p).reverse = js
  induction js with
  | nil => rfl
  | cons a js ih =>
    rw [List.map_cons,flips,List.foldr_cons,← flips,Local.flip,Function.update_of_ne (off a).symm,ih]

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Traces
