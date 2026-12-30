import IndexCache
import LazyJoint

/-! Compare two adaptive CPA tests by interpreting both against the same
fixed random function. The auxiliary union of finite address covers is
used in this proof only. Neither implementation needs to decide membership. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Game Figure5ResidualCPA DeferredSampling
open STChallenge (Counter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {O M C PK SK R : Type} {u cap : ℕ}
variable [Fintype O] [Nonempty O] [Fintype M] [Nonempty M]
  [Fintype R] [Nonempty R] [Fintype C]

theorem point_eq (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (a b : Lazy.Tree O u M C)
    (same : ∀ T, Lazy.fixed T a = Lazy.fixed T b) (bit v : Bool) (h : Counter u cap) :
    probOutput (point P pub bit (run a .empty) h) v =
      probOutput (point P pub bit (Lazy.run b []) h) v := by
  obtain ⟨o⟩ := ‹Nonempty O›
  let keys := Lazy.addresses a ∪ Lazy.addresses b
  apply (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp
  rw [run_eq, Lazy.run_mass P pub bit v h a [] keys Finset.subset_union_left (fun _ => o),
    Lazy.run_mass P pub bit v h b [] keys Finset.subset_union_right (fun _ => o)]
  simp_rw [same]

theorem game_eq (P : ExplicitPKE PK SK C M R) (u cap : ℕ)
    (a b : (Fin u → PK) → Lazy.Tree O u M C)
    (same : ∀ pub T, Lazy.fixed T (a pub) = Lazy.fixed T (b pub)) :
    (evalDist (runROM (indCPA (base P) u cap (fun pub => run (a pub) .empty)))).run =
    (evalDist (runROM (indCPA (base P) u cap (fun pub => Lazy.run (b pub) [])))).run := by
  rw [closed,closed]
  apply evalDist_ext_probEvent
  intro v
  simp only [STChallenge.bitGame,branch,probOutput_bind_eq_tsum]
  simp_rw [point_eq P _ _ _ (same _)]

end
end Frodo.Security.Figure5Matching.Resources.Indexed
