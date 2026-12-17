import SourceSetup
import WireInit
import Selector.QuantumJoint

/-! Identify both branches of the actual parallel source with the new tape
    average. This uses the existing law of the serialized random oracle and
    the same shared expansion table for every key and every challenge. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Figure5MeasuredCCA (mean_switch mean_xof)
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 4800
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub Figure5QuantumCPA.inputFinite

private theorem align {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C]
    (ea ea' : Fintype A) (eb eb' : Fintype B) (ec ec' : Fintype C) (f : A → B → C → ℝ) :
    (@mean _ ea (@flat _ ea _) fun a => @mean _ eb (@flat _ eb _) fun b =>
      @mean _ ec (@flat _ ec _) (f a b)) =
    (@mean _ ea' (@flat _ ea' _) fun a => @mean _ eb' (@flat _ eb' _) fun b =>
      @mean _ ec' (@flat _ ec' _) (f a b)) := by
  cases Subsingleton.elim ea ea'
  cases Subsingleton.elim eb eb'
  cases Subsingleton.elim ec ec'
  rfl

variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [Fintype (Setup p u)]

def actual (base : Ietf.Primitives) (A : Parallel.Strategy p W n u) (c : ℕ)
    (θ : Setup p u) (b : Bool) : ℝ :=
  let a := cfg base c θ
  actualMean (primitives p base θ.2.1) a b (A.play a.pubs) (A.initial a.pubs)

theorem source_eq_mean (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (c : ℕ) (b : Bool) :
    Parallel.source base A c b = mean (law p u) (fun θ => actual base A c θ b) := by
  rw [mean_law,Parallel.source]
  apply congrArg (mean _)
  funext coins
  rw [mean_switch _ (tableLaw p)]
  apply congrArg (mean _)
  funext T
  let score := fun (g : G₁ p) (tape : Tape p u c) (f : F p) (h : G₂ p) =>
    let pr := primitives p base T
    let a := generate pr coins tape g f
    Parallel.batched pr a b h (A.play a.pubs) Hist.empty (A.initial a.pubs)
  have normalize (g : G₁ p) : actual base A c (coins,T,g) b =
      mean (flat (Tape p u c)) fun tape => mean (flat (F p)) fun f =>
        mean (flat (G₂ p)) (score g tape f) := by
    unfold actual actualMean
    exact align _ _ _ _ _ _ (score g)
  simp only [normalize]
  rw [mean_switch (flat (G₁ p)) (flat (Tape p u c))]
  apply congrArg (mean _)
  funext tape
  let eval := fun (g : G₁ p) (h : G₂ p) (f : F p) =>
    let pr := primitives p base T
    let a := generate pr coins tape g f
    Parallel.batched pr a b h (A.play a.pubs) Hist.empty (A.initial a.pubs)
  change (mean (flat (Figure5QuantumCPA.Raw p)) fun raw => let v := restrictions p raw; eval v.1 v.2.1 v.2.2) = _
  rw [mean_xof eval]

theorem measuredAdv_eq_mean (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (c : ℕ) :
    Parallel.ScoreCarry.measuredAdv base A c =
      |mean (law p u) (fun θ => actual base A c θ true) -
       mean (law p u) (fun θ => actual base A c θ false)| := by
  rw [Parallel.ScoreCarry.measuredAdv_eq,source_eq_mean,source_eq_mean]

end
end Frodo.Security.SeedOnly.Wire
