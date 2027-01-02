import RouteReadGood
import RouteExact
import BranchLower
import StructStage

/-! Exact finite realization survives reply lowering and every pass,
including dirty records, branch dispatch and clocks beyond the last node. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c : ℕ}

open QuantumChallengeCell
open private Branch.switch Branch.large Branch.liftProbe Branch.request from BranchLower
variable {I J M Y H : Type} [Fintype I] {msg : H → J → M}

def Compilable (p : Profile) {I J M Y H : Type} [Fintype I] {msg : H → J → M} :
    Control.Tree I J M Y H msg → Prop
  | .done _ => True
  | .gate U t => Exact p U ∧ Compilable p t
  | .split _ t => ∀ y, Compilable p (t y)
  | .probe q _ _ t => Exact p q.prepare ∧ Exact p q.reference ∧ Compilable p t

theorem Good.lower [Fintype M] {t : Branch.Tree I J M Y H msg} (s : Good p t) (b : M) :
    Compilable p (t.lower b) := by
  induction t with
  | done => trivial
  | gate U t ih =>
    rw [Good] at s
    rw [Branch.Tree.lower, Compilable]
    exact ⟨Exact.act (fun _ : M => U) (fun _ => s.1),ih s.2⟩
  | split f t ih =>
    rw [Good] at s
    rw [Branch.Tree.lower, Compilable]
    rintro (y|_)
    · exact ih y (s y)
    · trivial
  | probe q v same t ih =>
    rw [Good] at s
    rw [Branch.Tree.lower, Compilable]
    exact ⟨Exact.act (fun _ : M => q.prepare) (fun _ => s.1),
      Exact.act (fun _ : M => q.reference) (fun _ => s.2.1),ih s.2.2⟩
  | ask cand ref key same t ih =>
    rw [Good] at s
    rw [Branch.Tree.lower, Compilable, Compilable]
    refine ⟨Exact.id p _, Exact.perm p
      ((Equiv.swap b ref).prodCongr (Equiv.refl I)), ?_⟩
    rintro (_|m)
    · trivial
    · exact ⟨Exact.perm p ((Equiv.swap m b).prodCongr (Equiv.refl I)), ih m (s m)⟩

variable [Fintype Y]
open Control.Structural

theorem Exact.lift {U : Unitary I} (s : Exact p U) (Y : Type) [Fintype Y] (n : ℕ) :
    Exact p (Control.liftGate Y U n) := by
  induction n with
  | zero => exact s
  | succ n ih => exact Exact.act (fun _ : Y => Control.liftGate Y U n) (fun _ => ih)

theorem Compilable.tick_exact {t : Control.Tree I J M Y H msg} (s : Compilable p t)
    (z : Y) (n : ℕ) (pass : Pass) (j : ℕ) : Exact p ((tick t n pass j).eval z) := by
  induction t generalizing n pass j with
  | done => rw [tick,Inst.eval]; exact Exact.id p _
  | gate U t ih =>
    rw [Compilable] at s
    cases j with
    | zero =>
      rw [tick]
      split
      · exact s.1.lift _ _
      · exact Exact.id p _
    | succ j => rw [tick]; exact ih s.2 n pass j
  | split f t ih =>
    rw [Compilable] at s
    cases n with
    | zero => rw [tick,Inst.eval]; exact Exact.id p _
    | succ n =>
      cases j with
      | zero =>
        rw [tick]
        split
        · exact Exact.perm p (Control.recordPerm z f n)
        · exact Exact.id p _
      | succ j =>
        rw [tick,Inst.eval]
        exact Exact.act _ (fun y => ih y (s y) n pass j)
  | probe q V same t ih =>
    rw [Compilable] at s
    cases j with
    | zero =>
      cases pass with
      | boot | off => exact Exact.id p _
      | pre k =>
        cases k with
        | zero => exact s.1.lift Y n
        | succ => exact Exact.id p _
      | post k =>
        cases k with
        | zero => exact s.2.1.lift Y n
        | succ => exact Exact.id p _
    | succ j => rw [tick]; exact ih s.2.2 n (advance pass) j

theorem Good.tick_exact [Fintype M] {t : Branch.Tree I J M Y H msg} (s : Good p t)
    (b : M) (z : Y ⊕ M) (n : ℕ) (pass : Pass) (j : ℕ) :
    Exact p ((tick (t.lower b) n pass j).eval z) :=
  (s.lower b).tick_exact z n pass j

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
