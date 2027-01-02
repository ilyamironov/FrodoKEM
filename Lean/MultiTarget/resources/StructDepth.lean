import StructStage
import PublicTest
/-! One source decapsulation can open two history registers and one
probe and clean a reply. Count all four even when the request is refused. -/
namespace Frodo.Security.SeedOnly.Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.Control.Structural
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option pp.maxSteps 350
private theorem ask_bound {I J M Y H : Type} [Fintype I] [Fintype M]
    {msg : H → J → M} {d : ℕ} (cand : Finset (J × M)) (ref : M) (key : H → M)
    (same : ∀ h, ¬(∃ a ∈ cand, msg h a.1 = a.2) → key h = ref)
    (t : M → Branch.Tree I J M Y H msg) (b : M) (ih : ∀ a, Within ((t a).lower b) d) :
    Within ((Branch.Tree.ask cand ref key same t).lower b) (d+3) := by
  simp only [Branch.Tree.lower, Within]
  refine ⟨by omega,by omega,?_⟩
  rintro (_ | a)
  · trivial
  · simp only [Within]
    exact ⟨by omega, ih a⟩

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "A" => Code u c D M S R C M Z
local notation "X" => D × M × S
attribute [local instance 2000] Classical.typeDecidableEq

inductive Steps : A → ℕ → Prop where
  | done (E) (d) : Steps (.done E) d
  | gate (U) {a : A} {d} : Steps a d → Steps (.gate U a) (d+1)
  | lane (p : Port X (R × M) Z) (f : Port (C × S × M) M Z) {a : A} {d} :
      Steps a d → Steps (.pair p (.final f a)) (d+1)
  | observe (p) {a : Z → A} {d} : (∀ o, Steps (a o) d) → Steps (.observe p a) (d+1)
  | challenge (j) {a : C × S × M → A} {d} : (∀ o, Steps (a o) d) → Steps (.challenge j a) d
  | decap (i ct s) {a : Option M → A} {d} : (∀ o, Steps (a o) d) → Steps (.decap i ct s a) (d+4)
  | more {a : A} {d e} : Steps a d → d ≤ e → Steps a e

theorem Steps.bound (V : View u c D M S R C) (b : M) {a : A} {d}
    (s : Steps a d) (l : List (Slot u c)) :
    Within ((realize V a l).lower b) d := by
  induction s generalizing l with
  | done => trivial
  | more _ le ih => exact (ih l).mono le
  | gate _ _ ih =>
    rw [realize,Branch.Tree.lower,Within]
    exact ⟨Nat.zero_lt_succ _,ih l⟩
  | lane _ _ _ ih =>
    rw [realize]
    split
    · rw [Branch.Tree.lower,Within]
      exact ⟨Nat.zero_lt_succ _,ih l⟩
    · trivial
  | observe _ _ ih =>
    rw [realize,Branch.Tree.lower,Within]
    refine ⟨Nat.zero_lt_succ _,?_⟩
    rintro ((y|_)|_)
    · exact ih y l
    · trivial
    · trivial
  | challenge _ _ ih =>
    rw [realize]
    exact ih _ _
  | decap i ct s _ ih =>
    rw [realize]
    split
    · exact (ih none l).mono (Nat.le_add_right _ _)
    rw [Branch.Tree.lower,Within]
    refine ⟨Nat.zero_lt_succ _,?_⟩
    rintro ((_|x)|_)
    · trivial
    · exact ask_bound _ _ _ _ _ b (fun a => ih (some a) l)
    · trivial
end
end Frodo.Security.SeedOnly.Transport
