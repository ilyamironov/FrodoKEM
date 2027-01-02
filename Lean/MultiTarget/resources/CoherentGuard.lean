import CoherentGuardBank

/-! Compilation of a branch over one control bit. A single dirty register
serves all row lookups, including the inverse sweep. -/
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


def width : Circuit p I → ℕ
  | .fixed _ => 0
  | @Circuit.lookup _ _ _ _ _ b _ _ => b
  | .seq a d => max a.width d.width
  | .inverse a => a.width

def switched (B : ℕ) (U : Unitary I) : Unitary (Borrow.Work B I) :=
  act (fun x : Bool × Word B => if x.1 then U else LinearIsometryEquiv.refl ℂ _)

def control (B : ℕ) : (a : Circuit p I) → a.width ≤ B → Circuit p (Borrow.Work B I)
  | .fixed U,_ => .fixed (switched B U)
  | @Circuit.lookup _ _ _ _ _ _ e code,h => Borrow.pair h e code
  | .seq a d,h => .seq (control B a (max_le_iff.mp h).1) (control B d (max_le_iff.mp h).2)
  | .inverse a,h => .inverse (control B a h)

theorem switched_trans (B : ℕ) (U V : Unitary I) :
    (switched B U).trans (switched B V) = switched B (U.trans V) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨⟨c,x⟩,i⟩
  cases c <;> rfl

theorem switched_symm (B : ℕ) (U : Unitary I) :
    (switched B U).symm = switched B U.symm := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨⟨c,x⟩,i⟩
  cases c <;> rfl

theorem control_run (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) (T : Table p) :
    (a.control B fits).run T =
      act (fun x : Bool × Word B => if x.1 then a.run T else LinearIsometryEquiv.refl ℂ _) := by
  change _ = switched B (a.run T)
  induction a with
  | fixed => rfl
  | lookup e code => exact Borrow.pair_run fits e code T
  | seq a d ha hd => rw [control,run,ha,hd,switched_trans,run]
  | inverse a ha =>
    exact (congrArg (fun u : Unitary _ => u.symm) (ha fits)).trans (switched_symm B _)

theorem control_queries (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) :
    (a.control B fits).queries = 2*a.queries := by
  unfold queries
  induction a with
  | fixed | lookup => rfl
  | seq a d ha hd => rw [control,charge,ha,hd,charge,Nat.mul_add]
  | inverse a ha => exact ha fits

theorem control_locals (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) :
    (a.control B fits).locals = a.locals + 2*a.queries := by
  unfold locals queries
  induction a with
  | fixed | lookup => rfl
  | seq a d ha hd => rw [control,charge,ha,hd,charge,charge]; omega
  | inverse a ha => exact ha fits

theorem width_free (a : Circuit p I) (h : a.queries = 0) : a.width = 0 := by
  unfold queries at h
  induction a with
  | fixed => rfl
  | lookup => cases h
  | seq a b ha hb => rw [charge] at h; rw [width,ha (by omega),hb (by omega)]; rfl
  | inverse a ha => exact ha h

theorem width_reserve (Y : Type) [Fintype Y] (a : Circuit p I) :
    (a.reserve Y).width = a.width := by
  induction a with
  | fixed | lookup => rfl
  | seq a d ha hd => rw [reserve,width,ha,hd,width]
  | inverse a ha => exact ha

end
end Frodo.Security.Shared.Circuit
