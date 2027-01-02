import CoherentGuard

/-! Predicate control with a shared dirty word, for arbitrary coherent payloads.
The predicate is used only in the two transfers. Neither the lookup
addresses nor the circuit length enumerate the payload alphabet. -/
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

namespace Predicate
open Borrow
variable {F : Type} [Fintype F]

abbrev Space (F : Type) (B : ℕ) (I : Type) := F × Word B × I

def routing (B : ℕ) (e : I ≃ Basis (Address p) R b) :
    Space F B I ≃ Basis (Address p) (F × Word b × R) B where
  toFun x := ((e x.2.2).1,x.2.1,x.1,(e x.2.2).2)
  invFun x := (x.2.2.1,x.2.1,e.symm (x.1,x.2.2.2))
  left_inv x := by simp
  right_inv x := by simp

def readTo (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b) :
    Circuit p (Space F B I) :=
  .lookup (H:=F × Word b × R) (b:=B) (routing (F:=F) B e) (padded h code)

theorem readTo_apply (h : b ≤ B) (e : I ≃ Basis (Address p) R b)
    (code : Answer p ↪ Word b) (T : Table p) (ψ : State (Space F B I))
    (a : Address p) (y : Word b) (r : R) (c : F) (x : Word B) :
    (readTo h e code).run T ψ (c,x,e.symm (a,y,r)) =
      ψ (c,wordXor x (Borrow.pad h (code (Shared.read T a))),e.symm (a,y,r)) :=
  query_apply (routing (F:=F) B e) (padded h code) T ψ a x (c,y,r)

variable (test : F → Bool)

def move (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (z : Space F B I) : Space F B I :=
  (z.1,z.2.1,e.symm ((e z.2.2).1,toggle h (test z.1) z.2.1 (e z.2.2).2.1,(e z.2.2).2.2))

theorem invol (h : b ≤ B) (e : I ≃ Basis (Address p) R b) :
    Function.Involutive (move test h e) := by
  rintro ⟨c,x,i⟩
  simp only [move,Equiv.apply_symm_apply,toggle_twice,Prod.mk.eta,Equiv.symm_apply_apply]

def transfer (h : b ≤ B) (e : I ≃ Basis (Address p) R b) : Unitary (Space F B I) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk _ _ (invol test h e) (invol test h e))

theorem transfer_apply (h : b ≤ B) (e : I ≃ Basis (Address p) R b)
    (ψ : State (Space F B I)) (a : Address p) (y : Word b) (r : R) (c : F) (x : Word B) :
    transfer test h e ψ (c,x, e.symm (a,y,r)) =
      ψ (c,x,e.symm (a,toggle h (test c) x y,r)) := by
  change ψ (move test h e _) = _
  simp [move]

def pair (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b) :
    Circuit p (Space F B I) :=
  let r := readTo (F:=F) h e code
  let m := Circuit.fixed (p:=p) (transfer test h e)
  .seq r (.seq m (.seq r m))

theorem pair_run (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b)
    (T : Table p) : (pair test h e code).run T =
      act (fun x => act (fun _ : Word B => if test x then Shared.query e code T else LinearIsometryEquiv.refl ℂ _)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨c,x,i⟩
  obtain ⟨⟨a,y,r⟩,rfl⟩ := e.symm.surjective i
  simp only [pair,run,LinearIsometryEquiv.trans_apply,transfer_apply,readTo_apply,
    QROM.wordXor_cancel,Borrow.cancel,act_apply]
  cases ht : test c
  · rfl
  · simp only [ite_true,query_apply]
    rfl

def bundle (B : ℕ) (f : F → Unitary I) : Unitary (Space F B I) :=
  act (fun x => act (fun _ : Word B => f x))

theorem bundle_trans (B : ℕ) (f g : F → Unitary I) :
    (bundle B f).trans (bundle B g) = bundle B (fun x => (f x).trans (g x)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨c,x,i⟩
  rfl

theorem bundle_symm (B : ℕ) (f : F → Unitary I) :
    (bundle B f).symm = bundle B (fun x => (f x).symm) := by
  rfl

def switched (B : ℕ) (U : Unitary I) : Unitary (Space F B I) :=
  bundle B fun x => if test x then U else LinearIsometryEquiv.refl ℂ _

def control (B : ℕ) : (a : Circuit p I) → a.width ≤ B → Circuit p (Space F B I)
  | .fixed U,_ => .fixed (switched test B U)
  | @Circuit.lookup _ _ _ _ _ _ e code,h => pair test h e code
  | .seq a d,h => .seq (control B a (max_le_iff.mp h).1) (control B d (max_le_iff.mp h).2)
  | .inverse a,h => .inverse (control B a h)

theorem switched_trans (B : ℕ) (U V : Unitary I) :
    (switched test B U).trans (switched test B V) = switched test B (U.trans V) := by
  unfold switched
  rw [bundle_trans]
  apply congrArg (bundle B)
  funext c
  cases test c <;> rfl

theorem switched_symm (B : ℕ) (U : Unitary I) :
    (switched test B U).symm = switched test B U.symm := by
  unfold switched
  rw [bundle_symm]
  apply congrArg (bundle B)
  funext c
  cases test c <;> rfl

theorem control_run (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) (T : Table p) :
    (control test B a fits).run T =
      switched test B (a.run T) := by
  induction a with
  | fixed => rfl
  | lookup e code => exact pair_run test fits e code T
  | seq a d ha hd => rw [control,run,ha,hd,switched_trans,run]
  | inverse a ha =>
    exact (congrArg (fun u : Unitary _ => u.symm) (ha fits)).trans (switched_symm test B _)

theorem control_queries (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) :
    (control test B a fits).queries = 2*a.queries := by
  unfold queries
  induction a with
  | fixed | lookup => rfl
  | seq a d ha hd => rw [control,charge,ha,hd,charge,Nat.mul_add]
  | inverse a ha => exact ha fits

theorem control_locals (B : ℕ) (a : Circuit p I) (fits : a.width ≤ B) :
    (control test B a fits).locals = a.locals + 2*a.queries := by
  unfold locals queries
  induction a with
  | fixed | lookup => rfl
  | seq a d ha hd => rw [control,charge,ha,hd,charge,charge]; omega
  | inverse a ha => exact ha fits

end Predicate
end
end Frodo.Security.Shared.Circuit
