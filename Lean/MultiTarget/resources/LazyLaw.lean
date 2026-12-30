import LazyCore
import SecurityProofs.AppendixC.SaltPostprocess

/-! Exact deferred sampling for the CPA program, including arbitrary
adaptive interleavings with private draws and left-or-right calls. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5ResidualCPA DeferredSampling
open STChallenge (Counter)
open UCCAAverage (uniform_mass)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

open private DeferredSampling.resample from SecurityProofs.Shared.DeferredSampling
open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask
  Figure5ResidualCPA.point_sample Figure5ResidualCPA.point_ask from SecurityProofs.Figure5.ResidualCPA

variable {O M C PK SK R : Type} {u cap : ℕ}

/-- Complete only unread entries. This function is used by the coupling
and never by the on-demand interpreter. -/
def complete (l : Cache O) (b : Finset Bits) (outside : Bits → O) (T : b → O) (x : Bits) :=
  (l.lookup x).getD (extend b outside T x)

theorem complete_push (l : Cache O) (b : Finset Bits) (outside : Bits → O) (T : b → O)
    (x : Bits) (hx : x ∈ b) (y : O) (miss : l.lookup x = none) :
    complete ((x,y)::l) b outside T =
      complete l b outside (Function.update T ⟨x,hx⟩ y) := by
  funext a
  by_cases eq : a = x
  · subst a
    simp [complete,extend,hx,miss]
  · have ne (ha : a ∈ b) : (⟨a,ha⟩ : b) ≠ ⟨x,hx⟩ :=
      fun h => eq (congrArg Subtype.val h)
    by_cases ha : a ∈ b <;>
      simp [complete,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,extend,ha,Function.update,ne]

variable [Fintype O] [Nonempty O] [Fintype M] [Nonempty M] [Fintype R] [Nonempty R] [Fintype C]

omit [Fintype M] [Nonempty M] [Fintype C] in
/-- Even when the CPA counter is full, the outcome is independent of
all subsequent branches. -/
private theorem ask_full (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (bit : Bool)
    (h : Counter u cap) (j : Fin u) (m₀ m₁ : M) (full : ¬ (h.entries j).length < cap)
    (k : C → Result u M C Bool) :
    point P pub bit (Figure5ResidualCPA.ask j m₀ m₁ >>= k) h =
      runROM (failure : PublicComp STBaseIND.Trivial Bool) := by
  unfold point STEventIND.decision Figure5ResidualCPA.ask
  rw [SaltPostprocess.play_full _ _ _ _ _ _ _ full, failure_bind]

theorem run_mass (P : ExplicitPKE PK SK C M R) (pub : Fin u → PK) (bit : Bool)
    (v : Bool) (h : Counter u cap) (a : Tree O u M C) (l : Cache O)
    (b : Finset Bits) (cover : addresses a ⊆ b) (outside : Bits → O) :
    (probOutput (point P pub bit (run a l) h) v).toReal =
      mean fun T : b → O =>
        (probOutput (point P pub bit (fixed (complete l b outside T) a) h) v).toReal := by
  induction a generalizing h l with
  | done z => simp only [run,fixed,mean_const]
  | draw X k ih =>
    simp only [addresses,Finset.biUnion_subset] at cover
    simp only [run,fixed,Figure5ResidualCPA.point_sample,uniform_mass]
    rw [mean_comm (X:=↥b → O)]
    exact congrArg mean (funext fun z => ih z h l (cover z (Finset.mem_univ z)))
  | challenge j m₀ m₁ k ih =>
    simp only [addresses,Finset.biUnion_subset] at cover
    by_cases room : (h.entries j).length < cap
    · simp only [run,fixed,Figure5ResidualCPA.point_ask _ _ _ _ _ _ _ _ room,uniform_mass]
      rw [mean_comm (X:=↥b → O)]
      exact congrArg mean (funext fun z => ih _ _ l (cover _ (Finset.mem_univ _)))
    · simp only [run,fixed,ask_full _ _ _ _ _ _ _ room,mean_const]
  | read x k ih =>
    simp only [addresses,Finset.insert_subset_iff,Finset.biUnion_subset] at cover
    obtain ⟨hx,rest⟩ := cover
    rw [run]
    cases get : l.lookup x with
    | some y =>
      have atx (T : b → O) : complete l b outside T x = y := by simp [complete,get]
      simp only [fixed,atx]
      exact ih y h l (rest y (Finset.mem_univ y))
    | none =>
      simp only [Figure5ResidualCPA.point_sample,uniform_mass,fixed]
      have atx (T : b → O) : complete l b outside T x = T ⟨x,hx⟩ := by
        simp [complete,get,extend,hx]
      simp_rw [atx]
      rw [DeferredSampling.resample (O:=O) (⟨x,hx⟩ : b) (fun T y =>
        (probOutput (point P pub bit (fixed (complete l b outside T) (k y)) h) v).toReal)]
      apply congrArg mean
      funext y
      rw [ih y h ((x,y)::l) (rest y (Finset.mem_univ y))]
      simp_rw [complete_push l b outside _ x hx y get]

end
end Frodo.Security.Figure5Matching.Resources.Lazy
