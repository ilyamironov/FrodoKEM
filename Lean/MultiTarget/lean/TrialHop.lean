import TrialMean
import Weighted

/-! Apply the conditional selector bound before averaging. The hash queries,
salts and chosen identities can all be correlated with one another. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open Games
open scoped Classical
open private split_mean from Joint
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
section
attribute [local instance 2000] Classical.typeDecidableEq

private theorem rearrange {T F V S X R M : Type}
    [Fintype T] [Nonempty T] [Fintype F] [Nonempty F] [Fintype V] [Nonempty V]
    [Fintype S] [Nonempty S] [Fintype X] [LinearOrder X]
    [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
    (e : V × V × S ≃ T) (a : T → F → (X → R × M) → ℝ) (g : T → F → (X → M) → ℝ)
    (cost : (X → M) → F → V → V → S → ℝ)
    (point : ∀ k f v m s, |(randomSeedMean fun h => a (e (v,m,s)) f (SeedOnly.join h k)) -
        g (e (v,m,s)) f k| ≤ cost k f v m s) :
    |(mean (flat T) fun t => mean (flat F) fun f => mean (flat (X → R × M)) (a t f)) -
       (mean (flat (X → M)) fun k => mean (flat F) fun f => mean (flat V) fun v =>
         mean (flat V) fun m => mean (flat S) fun s => g (e (v,m,s)) f k)| ≤
      mean (flat (X → M)) fun k => mean (flat F) fun f => mean (flat V) fun v =>
         mean (flat V) fun m => mean (flat S) (cost k f v m) := by
  let sim := fun t f k => randomSeedMean (fun h => a t f (SeedOnly.join h k))
  have swap := regroup e a sim (fun _ => 0) (by
    intro f v m s
    unfold sim
    rw [ordinary,ordinary,abs_nonpos_iff,sub_eq_zero]
    exact split_mean (a (e (v,m,s)) f))
  rw [const_mean,abs_nonpos_iff,sub_eq_zero] at swap
  rw [swap]
  apply (mean_abs_diff _ _ _).trans
  apply mean_mono
  intro k _
  apply (mean_abs_diff _ _ _).trans
  apply mean_mono
  intro f _
  apply (mean_abs_diff _ _ _).trans
  apply mean_mono
  intro v _
  apply (mean_abs_diff _ _ _).trans
  apply mean_mono
  intro m _
  exact (mean_abs_diff _ _ _).trans (mean_mono _ fun s _ => point k f v m s)
end

variable {p : Profile} {u c n : ℕ} {W : Type} [Fintype W]
local notation "Work" => Parallel.Work p W n
local notation "Program" => Parallel.Program p W n u
variable (pr : Ietf.Primitives) (a : Config p u c)
variable [NeZero u] [LinearOrder (Derive p)]

def trialRate (b : Bool) (z : Seed p) (t : Program) (ψ : State Work) (Q : ℕ) :
    Trial p u c ℝ :=
  fun k f v m s => ∑ i,
    weight pr {a with tape := tapeIso p u c (v,m,s),f} k b z t ψ Q i *
      GHS5.singleWorst (registered pr a) (listed a i)

theorem first_hop (inj : Function.Injective (digest a))
    (b : Bool) (z : Seed p) (t : Program) (ψ : State Work) (unit : ‖ψ‖ = 1)
    (D Q d : ℕ) (fit : Parallel.Fits t D Q d)
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered pr a) (digest a i) ε) :
    |actualMean pr a b t ψ - simMean pr a b z t ψ| ≤
      avgTrial p u c (fun k f v m s =>
        GHS5.failurePrice Q d (trialRate pr a b z t ψ Q k f v m s) ε (GHS5.peak s) +
          GHS5.jointPrice ε Q d (GHS5.peak s)) := by
  let : ∀ (A : Type), DecidableEq A := Classical.typeDecidableEq
  refine rearrange (F:=F p) (X:=Derive p) (R:=Seed p) (M:=Field p) (tapeIso p u c)
    (fun tape f h => Parallel.batched pr {a with tape,f} b h t Hist.empty ψ)
    (fun tape f g => runSim pr {a with tape,f} g b z t ψ)
    (fun k f v m s =>
        GHS5.failurePrice Q d (trialRate pr a b z t ψ Q k f v m s) ε (GHS5.peak s) +
          GHS5.jointPrice ε Q d (GHS5.peak s)) ?_
  intro k f v m s
  exact branch_selected pr {a with tape := tapeIso p u c (v,m,s),f} inj k b z t ψ unit Q d
    (parallel_bound a t D Q d fit) ε lo hi spr
end
end Frodo.Security.SeedOnly.Wire
