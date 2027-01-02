import StructStage
import SparseCompiler

/-! Exact sparse storage invariant inside a pass. Unequal branch depths
can put the unique weight-increasing operation at different ticks. Credit
is given separately on each recorded path, never once per physical tick. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

open SeedOnly.SparseDB (recordWeight Band Valid lift_band record_band Safe)
variable (w : I → ℕ) (z : Y) (t : Tree I J M Y H msg) (B : ℕ)

def credit : Pass → ℕ
  | .post 0 => 1
  | _ => 0

def left : Pass → ℕ
  | .post _ => 1
  | _ => 0

theorem charge (b : Pass) : credit b + left (advance b) ≤ left b := by
  cases b with
  | pre i | post i => cases i <;> exact le_rfl
  | _ => exact le_rfl

def live (w : I → ℕ) : Tree I J M Y H msg → (n : ℕ) → ℕ → Pass → ℕ → Space I Y n → Prop
  | _, n, B, _, 0, x => recordWeight w Y n x ≤ B
  | .gate _ t, n, B, b, i+1, x => live w t n B b i x
  | .probe _ _ _ t, n, B, b, i+1, x => live w t n (B+credit b) (advance b) i x
  | .split _ a, n+1, B, b, i+1, x => live w (a x.1) n B b i x.2
  | .done _, n, B, _, _+1, x => recordWeight w Y n x ≤ B
  | .split _ _, 0, B, _, _+1, x => recordWeight w Y 0 x ≤ B

theorem live_max (n : ℕ) (b : Pass) (i : ℕ) (x : Space I Y n) (h : live w t n B b i x) :
    recordWeight w Y n x ≤ B + left b := by
  induction i generalizing n b B t with
  | zero => rw [live] at h; exact h.trans (Nat.le_add_right _ _)
  | succ i ih =>
    cases t with
    | done => rw [live] at h; exact h.trans (Nat.le_add_right _ _)
    | gate u t => rw [live] at h; exact ih _ _ _ _ _ h
    | probe p U s t =>
      rw [live] at h
      have := charge b
      exact (ih _ _ _ _ _ h).trans (by omega)
    | split f a =>
      cases n with
      | zero => rw [live] at h; exact h.trans (Nat.le_add_right _ _)
      | succ n => rw [live] at h; exact ih _ B n b x.2 h

private theorem output {u : Unitary I} (h : Band w u k) (x : I) (hx : w x ≤ B)
    (y : I) (hy : u (EuclideanSpace.single x 1) y ≠ 0) : w y ≤ B+k := by
  have inb : SeedOnly.SparseDB.Within w B (EuclideanSpace.single x 1) := by
    intro a ha
    have ne : a ≠ x := fun e => by subst a; omega
    simp [ne]
  exact le_of_not_gt (fun hi => hy (h.go B _ inb y hi))

private theorem band_zero (b : Pass) (v : Valid w t) (n : ℕ) :
    Band (recordWeight w Y n) ((tick t n b 0).eval z)
      (match t with | .probe .. => credit b | _ => 0) := by
  cases t with
  | done => exact .refl _
  | gate u t =>
    rw [tick]; split
    · exact lift_band Y v.1 n
    · exact .refl _
  | split f a =>
    cases n with
    | zero => exact .refl _
    | succ n =>
      rw [tick]; split
      · exact record_band z f n
      · exact .refl _
  | probe p U s t =>
    cases b with
    | pre i =>
      cases i with
      | zero => exact lift_band Y v.1.1 n
      | succ i => exact .refl _
    | post i =>
      cases i with
      | zero => exact lift_band Y v.1.2 n
      | succ i => exact .refl _
    | _ => exact .refl _

set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq
private theorem fork {P Q : Y → I → Prop} {U : Y → Unitary I}
    (ih : ∀ a i, P a i → ∀ j, U a (EuclideanSpace.single i 1) j ≠ 0 → Q a j)
    (x : Y × I) (hx : P x.1 x.2) (y : Y × I)
    (hy : act U (EuclideanSpace.single x 1) y ≠ 0) : Q y.1 y.2 := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  change U b (row (EuclideanSpace.single (a,i) 1) b) j ≠ 0 at hy
  by_cases eq : b = a
  · subst b
    rw [show row (EuclideanSpace.single (a,i) 1) a = EuclideanSpace.single i 1 by
      ext k; simp [row]] at hy
    exact ih a i hx j hy
  · rw [show row (EuclideanSpace.single (a,i) 1) b = 0 by
      ext k; simp [row,eq],map_zero] at hy
    exact (hy rfl).elim

theorem tick_live (n : ℕ) (b : Pass) (i : ℕ) (v : Valid w t)
    (x : Space I Y n) (hx : live w t n B b i x)
    (y : Space I Y n) (hy : (tick t n b i).eval z (EuclideanSpace.single x 1) y ≠ 0) :
    live w t n B b (i+1) y := by
  induction i generalizing n t B b with
  | zero =>
    rw [live] at hx
    have h := output _ B (band_zero w z t b v n) x hx y hy
    cases t with
    | split f a =>
      cases n with
      | zero => rw [live]; exact h
      | succ n =>
        rw [live]
        have init (r : Tree I J M Y H msg) (a : Space I Y n) :
            recordWeight w Y n a ≤ B → live w r n B b 0 a := by rw [live]; exact id
        exact init (a y.1) y.2 h
    | _ => simp only [live]; exact h
  | succ i ih =>
    cases t with
    | done =>
      rw [tick,Inst.eval] at hy
      rw [live] at hx ⊢
      exact output _ B (Band.refl _) x hx y hy
    | gate u t | probe p U s t =>
      rw [tick] at hy
      rw [live] at hx ⊢
      exact ih _ _ _ _ v.2 _ hx _ hy
    | split f a =>
      cases n with
      | zero =>
        rw [tick,Inst.eval] at hy
        rw [live] at hx ⊢
        exact output _ B (Band.refl _) x hx y hy
      | succ n =>
        rw [tick,Inst.eval] at hy
        rw [live] at hx ⊢
        exact fork (P:=fun j => live w (a j) n B b i)
          (Q:=fun j => live w (a j) n B b (i+1))
          (U:=fun j => (tick (a j) n b i).eval z)
          (fun j => ih _ _ _ _ (v j)) x hx y hy
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural
