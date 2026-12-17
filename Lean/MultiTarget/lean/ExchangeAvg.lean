import Exchange
import SecurityProofs.Quantum.RewindIND

/-! Average the exchanges under the actual message, salt and encryption tapes.
The pair charge uses the same salt in both checks. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Exchange
open Finset TwoSwaps
open Frodo Figure5MixtureSecurity SHAKEMatrix
open scoped Classical
noncomputable section

set_option maxHeartbeats 200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

section Averages
variable {A B C D E H : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype H]

theorem flat_eq [Nonempty A] (f : A → ℝ) :
    mean (flat A) f = uniform f := Public.uniform_mean f

theorem nest (f : A → B → ℝ) :
    uniform (fun a => uniform (f a)) = uniform (fun ab : A × B => f ab.1 ab.2) := by
  simp only [uniform,Fintype.sum_prod_type,Fintype.card_prod, ←sum_div,div_div,Nat.cast_mul]
  rw [mul_comm]

theorem nest3 (f : A → B → C → ℝ) :
    uniform (fun a => uniform fun b => uniform (f a b)) =
      uniform (fun t : A × B × C => f t.1 t.2.1 t.2.2) := by
  simp only [nest]

theorem pack [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (f : A → B → C → D → ℝ) :
    mean (flat A) (fun a => mean (flat B) fun b => mean (flat C) fun c => mean (flat D) (f a b c)) =
    mean (flat (A × B × C × D)) (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  simp only [flat_eq,nest]

theorem regroup (f : A → B → C → D → E → H → ℝ) :
    (uniform fun a => uniform fun b => uniform fun c => uniform fun d => uniform fun e =>
        uniform fun h => f a b c d e h) =
      (uniform fun d => uniform fun e => uniform fun h => uniform fun a => uniform fun b =>
        uniform fun c => f a b c d e h) := by
  let g (t : A × B × C) (u : D × E × H) := f t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2
  rw [nest3 (fun a b c => uniform fun d => uniform fun e => uniform fun h => f a b c d e h),
      nest3 (fun d e h => uniform fun a => uniform fun b => uniform fun c => f a b c d e h)]
  simp only [nest (A:=E) (B:=H),nest (A:=D) (B:=E × H),nest (A:=B) (B:=C),nest (A:=A) (B:=B × C)]
  exact flip g
end Averages

variable {J D M S C R : Type} [Fintype J] [Fintype D] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype C] [Fintype R] [Nonempty R]

abbrev Family (J M S R A : Type) := (J → M) → (J → S) → (J → R) → A

def before (dg : J → D) (body : (J → M) → (J → R) → J → C)
    (score : Family J M S R (Pay J D M S C)) (b : Bool) : ℝ :=
  mean (flat (G D M S)) fun g => mean (flat (F C S M)) fun f => mean (flat (J → M)) fun v =>
    mean (flat (J → M)) fun m => mean (flat (J → S)) fun s => mean (flat (J → R)) fun r =>
      score m s r g f (if b then f ∘ final (body m r) s (g ∘ addr dg s m) else v)

def after (gap : Family J M S R (Test J D M S C)) : ℝ :=
  mean (flat (J → M)) fun m => mean (flat (J → S)) fun s => mean (flat (J → R)) fun r =>
    mean (flat (G D M S)) fun g => mean (flat (F C S M)) fun f => mean (flat (J → M)) fun a =>
      mean (flat (J → M)) fun v => gap m s r g f a v

theorem before_eq (dg : J → D) (body : (J → M) → (J → R) → J → C)
    (score : Family J M S R (Pay J D M S C)) (b : Bool) :
    before dg body score b = uniform fun m => uniform fun s => uniform fun r =>
      arm dg (body m r) s m (score m s r) b := by
  simp only [before, flat_eq,arm]
  exact regroup (fun g f v m s r =>
    score m s r g f (if b then f ∘ final (body m r) s (g ∘ addr dg s m) else v))

theorem collision_avg :
    (uniform fun m : J → M => uniform fun s : J → S => uniform fun _ : J → R =>
      pairCost s m + uniform (pairCost s (M:=M))) ≤
      2 * (((Fintype.card J).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S:ℝ))) := by
  rw [flip (fun m : J → M => fun s : J → S => uniform fun _ : J → R =>
        pairCost s m + uniform (pairCost s (M:=M)))]
  apply le_of_eq_of_le _ (guard_cost (J:=J) (M:=M) (S:=S))
  apply congrArg uniform
  funext s
  simp only [const, plus]
  rfl

theorem compare_avg (dg : J → D) (body : (J → M) → (J → R) → J → C)
    (pad : M → Equiv.Perm M)
    (pads : ∀ (m : J → M) (f : (J → M) → ℝ),
      (∑ a : J → M, f (fun j => pad (a j) (m j))) = ∑ k, f k)
    (score : Family J M S R (Pay J D M S C)) (gap : Family J M S R (Test J D M S C))
    (prob : ∀ m s r g f v, 0 ≤ score m s r g f v ∧ score m s r g f v ≤ 1)
    (nn : ∀ m s r g f a v, 0 ≤ gap m s r g f a v)
    (matched : ∀ m s r g f a v, Good s m → Good s (keys m pad a) →
      |score m s r (Patch.patch (addr dg s m) g (keys m pad a))
        (Patch.patch (final (body m r) s (keys m pad a)) f v) v -
       score m s r (Patch.patch (addr dg s m) g (keys m pad a)) f v| ≤ 2 * gap m s r g f a v) :
    |before dg body score true - before dg body score false| ≤
      2 * (((Fintype.card J).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S:ℝ))) +
      2 * after gap := by
  have h (m s r) := compare dg (body m r) s m pad (pads m) (score m s r) (gap m s r)
    (prob m s r) (nn m s r) (matched m s r)
  simp only [before_eq, diff]
  apply (lift_abs fun m => lift_abs fun s => lift_abs fun r => h m s r).trans
  apply le_trans _ (add_le_add_left (collision_avg (J:=J) (M:=M) (S:=S) (R:=R)) (2 * after gap))
  exact le_of_eq (by simp only [after, flat_eq,plus,scale])

end
end Frodo.Security.QuantumPuncture.Rewind.Exchange
