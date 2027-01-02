import QSelected
import SharedQuantum

/-! One port is shared across all slots. Only the two lookup gates have access to
the table. Each local transformation is an involution on the whole register. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

open Arithmetic

abbrev Scratch (p : Profile) (m : ℕ) := PortT p × Bits m
abbrev Work (p : Profile) (m a : ℕ) (I : Type) := Scratch p m × ((Val a → Bool) × I)

def idle (p : Profile) : PortT p := (.inr (QSelected.zero _),PortGate.blank _)
def zero (p : Profile) (m : ℕ) : Scratch p m := (idle p,PortGate.blank m)

def wire (p : Profile) (m a : ℕ) (I : Type) :
    Work p m a I ≃ QROM.Basis (Shared.Address p) (Bits m × ((Val a → Bool) × I)) (rowBits p) where
  toFun x := (x.1.1.1,x.1.1.2,x.1.2,x.2)
  invFun y := (( (y.1,y.2.1),y.2.2.1),y.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ask (p : Profile) (m a : ℕ) (I : Type) [Fintype I] : Shared.Circuit p (Work p m a I) :=
  .lookup (H:=Bits m × ((Val a → Bool) × I)) (b:=rowBits p) (wire p m a I) (publicCode p)

theorem ask_apply (T : Table p) (ψ : State (Work p m a I)) (z : Shared.Address p)
    (y : Bits (rowBits p)) (b : Bits m) (dst : Val a → Bool) (x : I) :
    (ask p m a I).run T ψ (((z,y),b),dst,x) =
      ψ (((z,QROM.wordXor y (publicCode p (Shared.read T z))),b),dst,x) :=
  Shared.query_apply (wire p m a I) (publicCode p) T ψ z y (b,dst,x)

def shiftSeed (s : Seed p) (old : Seed p) : Seed p :=
  QSelected.fetchBytes (fun _ : Fin 1 => s) (Owner.hot 0) old

theorem shiftSeed_zero (s : Seed p) : shiftSeed s (QSelected.zero _) = s :=
  QSelected.fetchBytes_zero (fun _ : Fin 1 => s) 0

theorem shiftSeed_inv (s : Seed p) (v : Seed p) : shiftSeed s (shiftSeed s v) = v :=
  QSelected.fetchBytes_inv (fun _ : Fin 1 => s) 0 v

def shift (s : Seed p) : Shared.Address p → Shared.Address p := Sum.map id (shiftSeed s)

theorem shift_inv (s : Seed p) : Function.Involutive (shift s) := by
  rintro (v|v)
  · rfl
  · exact congrArg Sum.inr (shiftSeed_inv s v)

def feed (s : I → Seed p) (x : Work p m a I) : Work p m a I :=
  (((shift (s x.2.2) x.1.1.1,x.1.1.2),x.1.2),x.2)

theorem feed_inv (s : I → Seed p) : Function.Involutive (feed (a:=a) (m:=m) s) := by
  intro x
  simp only [feed,shift_inv _ _]

def flip (i : Fin m) (v : Bool) (b : Bits m) : Bits m :=
  QROM.wordXor b (fun j => if j = i then v else false)

def mark (i : Fin m) (e : I → Bits (rowBits p) → Bool) (x : Work p m a I) : Work p m a I :=
  ((x.1.1,flip i (e x.2.2 x.1.1.2) x.1.2),x.2)

theorem mark_inv (i : Fin m) (e : I → Bits (rowBits p) → Bool) :
    Function.Involutive (mark (p:=p) (a:=a) i e) := by
  intro x
  simp only [mark,flip,QROM.wordXor_cancel]

def invert {J : Type} [Fintype J] (f : J → J) (inv : Function.Involutive f) : Unitary J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f inv inv)

theorem invert_apply {J : Type} [Fintype J] (f : J → J) (inv : Function.Involutive f)
    (ψ : State J) (x : J) : invert f inv ψ x = ψ (f x) := rfl

def check (s : I → Seed p) (e : I → Bits (rowBits p) → Bool) (i : Fin m) :
    Shared.Circuit p (Work p m a I) :=
  let F : Shared.Circuit p (Work p m a I) := .fixed (invert (feed s) (feed_inv s))
  let M : Shared.Circuit p (Work p m a I) := .fixed (invert (mark (p:=p) i e) (mark_inv (p:=p) i e))
  .seq F (.seq (ask p m a I) (.seq M (.seq (ask p m a I) F)))

theorem check_charge (s : I → Seed p) (e : I → Bits (rowBits p) → Bool)
    (i : Fin m) (q l : ℕ) :
    (check (a:=a) s e i).charge q l = 2*q + 3*l := by
  simp only [check,ask,Shared.Circuit.charge]
  ring

theorem check_apply (s : I → Seed p) (e : I → Bits (rowBits p) → Bool) (i : Fin m)
    (T : Table p) (ψ : State (Work p m a I)) (b : Bits m) (dst : Val a → Bool) (x : I) :
    (check s e i).run T ψ ((idle p,b),dst,x) =
      ψ ((idle p,flip i (e x (publicCode p (.inr (T .enc (s x))))) b),dst,x) := by
  have blank (z : Bits (rowBits p)) : QROM.wordXor (PortGate.blank _) z = z := by
    funext j
    simp [QROM.wordXor,PortGate.blank]
  have back (z : Bits (rowBits p)) : QROM.wordXor z z = PortGate.blank _ := by
    funext j
    simp [QROM.wordXor,PortGate.blank]
  have init (r : Seed p) : shift r (.inr (QSelected.zero _)) = .inr r :=
    congrArg Sum.inr (shiftSeed_zero r)
  have undo (r : Seed p) : shift r (.inr r) = .inr (QSelected.zero _) := by
    exact (congrArg (shift r) (init r)).symm.trans (shift_inv r _)
  simp only [check,Shared.Circuit.run,LinearIsometryEquiv.trans_apply]
  rw [invert_apply]
  simp only [idle,feed,init]
  rw [ask_apply,blank,invert_apply]
  simp only [mark]
  rw [ask_apply,back,invert_apply]
  simp only [feed,undo,Shared.read]

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
