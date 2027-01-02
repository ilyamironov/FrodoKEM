import PrepLift

/-! A controlled XOR lookup using two unconditional lookups. The spare
word may start dirty, even entangled with the rest of the state. A second
controlled XOR cancels its initial contents and the second lookup
restores the spare word exactly. -/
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

namespace Borrow

abbrev Work (B : ℕ) (I : Type) := (Bool × Word B) × I

def low (h : b ≤ B) (x : Word B) : Word b := fun i => x (Fin.castLE h i)
def pad (_h : b ≤ B) (x : Word b) : Word B :=
  fun i => if k : i.val < b then x ⟨i.val,k⟩ else false

theorem low_pad (h : b ≤ B) (x : Word b) : low h (pad h x) = x := by
  funext i
  simp [low,pad,i.isLt]

def padded (h : b ≤ B) (code : Answer p ↪ Word b) : Answer p ↪ Word B :=
  code.trans ⟨pad h,(show Function.LeftInverse (low h) (pad h) from low_pad h).injective⟩

def routing (B : ℕ) (e : I ≃ Basis (Address p) R b) :
    Work B I ≃ Basis (Address p) (Bool × Word b × R) B where
  toFun x := ((e x.2).1,x.1.2,x.1.1,(e x.2).2)
  invFun x := ((x.2.2.1,x.2.1),e.symm (x.1,x.2.2.2))
  left_inv x := by simp
  right_inv x := by simp

def readTo (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b) :
    Circuit p (Work B I) :=
  .lookup (H:=Bool × Word b × R) (b:=B) (routing B e) (padded h code)

theorem readTo_apply (h : b ≤ B) (e : I ≃ Basis (Address p) R b)
    (code : Answer p ↪ Word b) (T : Table p) (ψ : State (Work B I))
    (a : Address p) (y : Word b) (r : R) (c : Bool) (x : Word B) :
    (readTo h e code).run T ψ ((c,x),e.symm (a,y,r)) =
      ψ ((c,wordXor x (pad h (code (Shared.read T a)))),e.symm (a,y,r)) :=
  query_apply (routing B e) (padded h code) T ψ a x (c,y,r)

/-- Apply one Toffoli for each enabled source bit. The gate pins are
the enable, the corresponding low bit of scratch and its target. -/
def toggle (h : b ≤ B) (c : Bool) (x : Word B) (y : Word b) : Word b :=
  fun i => y i ^^ (c && low h x i)

theorem toggle_twice (h : b ≤ B) (c : Bool) (x : Word B) (y : Word b) :
    toggle h c x (toggle h c x y) = y :=
  wordXor_cancel y (fun i => c && low h x i)

def move (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (z : Work B I) : Work B I :=
  (z.1,e.symm ((e z.2).1,toggle h z.1.1 z.1.2 (e z.2).2.1,(e z.2).2.2))

theorem invol (h : b ≤ B) (e : I ≃ Basis (Address p) R b) :
    Function.Involutive (move h e) := by
  rintro ⟨⟨c,x⟩,i⟩
  simp only [move,Equiv.apply_symm_apply,toggle_twice,Prod.mk.eta,Equiv.symm_apply_apply]

def transfer (h : b ≤ B) (e : I ≃ Basis (Address p) R b) : Unitary (Work B I) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk _ _ (invol h e) (invol h e))

theorem transfer_apply (h : b ≤ B) (e : I ≃ Basis (Address p) R b)
    (ψ : State (Work B I)) (a : Address p) (y : Word b) (r : R) (c : Bool) (x : Word B) :
    transfer h e ψ ((c,x), e.symm (a,y,r)) =
      ψ ((c,x),e.symm (a,toggle h c x y,r)) := by
  change ψ (move h e _) = _
  simp [move]

def pair (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b) :
    Circuit p (Work B I) :=
  let r := readTo h e code
  let m := Circuit.fixed (p:=p) (transfer h e)
  .seq r (.seq m (.seq r m))

theorem cancel (h : b ≤ B) (c : Bool) (x : Word B) (y z : Word b) :
    toggle h c (wordXor x (pad h z)) (toggle h c x y) =
      if c then wordXor y z else y := by
  funext i
  have hp : pad h z (Fin.castLE h i) = z i := congrFun (low_pad h z) i
  cases c <;> simp [toggle,low,wordXor,hp]

theorem pair_run (h : b ≤ B) (e : I ≃ Basis (Address p) R b) (code : Answer p ↪ Word b)
    (T : Table p) : (pair h e code).run T =
      act (fun x : Bool × Word B => if x.1 then Shared.query e code T else LinearIsometryEquiv.refl ℂ _) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨⟨c,x⟩,i⟩
  obtain ⟨⟨a,y,r⟩,rfl⟩ := e.symm.surjective i
  simp only [pair,run,LinearIsometryEquiv.trans_apply,transfer_apply,readTo_apply,
    QROM.wordXor_cancel,cancel,act_apply]
  cases c
  · rfl
  · simp only [ite_true,query_apply]
    rfl

end Borrow
end
end Frodo.Security.Shared.Circuit
