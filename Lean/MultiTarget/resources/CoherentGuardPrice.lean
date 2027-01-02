import CoherentGuard
import Polynomial

/-! Bit decomposition of the two transfer banks. The price of controlling
external fixed gates remains a separate tariff. -/
namespace Frodo.Security.Shared.Circuit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell QROM
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I R : Type} [Fintype I] [Fintype R] {b B : ℕ}

open Simulation

namespace Borrow

/-- One Toffoli. The source and target indices coincide only as numbers.
They refer to the borrowed word and the original answer wires respectively. -/
def fire (h : b ≤ B) (c : Bool) (x : Word B) (y : Word b) (i : Fin b) : Word b :=
  Function.update y i (y i ^^ (c && x (Fin.castLE h i)))

theorem apply_bank (h : b ≤ B) (c : Bool) (x : Word B) (y : Word b) (is : List (Fin b))
    (nd : is.Nodup) (i : Fin b) :
    is.foldl (fire h c x) y i = if i ∈ is then toggle h c x y i else y i := by
  induction is generalizing y with
  | nil => simp
  | cons j is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons,ih _ rest]
    by_cases e : i = j
    · subst j
      simp [fresh,fire,toggle,low]
    · simp [e,fire,toggle,low]

theorem bank_bits (h : b ≤ B) (c : Bool) (x : Word B) (y : Word b) :
    (List.finRange b).foldl (fire h c x) y = toggle h c x y ∧
    (List.finRange b).length = b := by
  refine ⟨funext fun i => ?_,List.length_finRange⟩
  rw [apply_bank h c x y _ (List.nodup_finRange b) i,ite_eq_left (List.mem_finRange i)]

theorem transfer_bits (h : b ≤ B) (e : I ≃ Basis (Address p) R b)
    (ψ : State (Work B I)) (a : Address p) (y : Word b) (r : R) (c : Bool) (x : Word B) :
    transfer h e ψ ((c,x), e.symm (a,y,r)) =
      ψ ((c,x),e.symm (a,(List.finRange b).foldl (fire h c x) y,r)) :=
  (bank_bits h c x y).1.symm ▸ transfer_apply h e ψ a y r c x

end Borrow

/-- Number of added Toffoli gates, counting row widths individually. -/
def transferCount : Circuit p I → ℕ
  | .fixed _ => 0
  | @Circuit.lookup _ _ _ _ _ b _ _ => 2*(List.finRange b).length
  | .seq a d => a.transferCount + d.transferCount
  | .inverse a => a.transferCount

theorem transfer_bound (a : Circuit p I) (fits : a.width ≤ B) :
    a.transferCount ≤ 2*a.queries*B := by
  unfold queries
  induction a with
  | fixed => exact Nat.zero_le _
  | lookup e code =>
    rw [transferCount,List.length_finRange,charge,Nat.mul_one]
    exact Nat.mul_le_mul_left _ fits
  | seq a d ha hd =>
    rw [width] at fits
    rw [transferCount,charge,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (ha (max_le_iff.mp fits).1) (hd (max_le_iff.mp fits).2)
  | inverse a ha => exact ha fits

def guardTime (x y : ℕ) := fun (a : Circuit p I) =>
  a.locals*y + a.transferCount + 2*a.queries*x

theorem control_budget (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) (x y : ℕ) :
    let g := a.control B fits
    guardTime x y a = a.locals*y + a.transferCount + g.queries*x ∧
    guardTime x y a ≤ a.locals*y + 2*a.queries*(B+x) ∧
    g.inverse.queries = g.queries ∧ g.inverse.locals = g.locals := by
  have bound := transfer_bound a fits
  dsimp only [guardTime]
  rw [control_queries,Nat.mul_add (2*a.queries)]
  exact ⟨rfl,by omega,control_queries _ _ _,rfl⟩

theorem control_poly {P : ℕ → Profile} {J : ℕ → Type} [∀ i, Fintype (J i)]
    {B X Y M : ℕ → ℕ} (C : ∀ i, Circuit (P i) (J i))
    (fits : ∀ i, (C i).width ≤ B i)
    (hq : Poly fun i => (C i).queries) (hl : Poly fun i => (C i).locals)
    (hb : Poly B) (hx : Poly X) (hy : Poly Y) (hm : Poly M) :
    Poly (fun i => guardTime (X i) (Y i) (C i)) ∧
    Poly (fun i => ((C i).control (B i) (fits i)).queries) ∧
    Poly (fun i => M i + (1+B i)) := by
  have extra := (Poly.const 2).mul hq
  refine ⟨((hl.mul hy).add (extra.mul (hb.add hx))).of_le (fun i =>
    (control_budget (B i) (C i) (fits i) (X i) (Y i)).2.1),?_,hm.add ((Poly.const 1).add hb)⟩
  simpa only [control_queries] using extra

end
end Frodo.Security.Shared.Circuit
