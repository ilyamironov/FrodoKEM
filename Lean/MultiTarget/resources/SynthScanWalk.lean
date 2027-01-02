import SynthScanPort

/-! Store one comparison flag per slot and reuse a single expansion port.
The operation between the forward sweep and its adjoint only changes the
destination. Both lemmas below apply to arbitrary amplitudes. -/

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

variable (s : I → Fin m → Seed p) (e : I → Fin m → Bits (rowBits p) → Bool)

def hit (T : Table p) (x : I) (i : Fin m) : Bool :=
  e x i (publicCode p (.inr (T .enc (s x i))))

def gather : List (Fin m) → Shared.Circuit p (Work p m a I)
  | [] => .fixed (LinearIsometryEquiv.refl ℂ _)
  | i :: is => .seq (gather is) (check (fun x => s x i) (fun x => e x i) i)

theorem gather_charge (is : List (Fin m)) (q l : ℕ) :
    (gather (a:=a) s e is).charge q l = l + is.length * (2*q + 3*l) := by
  induction is with
  | nil => simp [gather,Shared.Circuit.charge]
  | cons i is ih =>
    rw [gather,Shared.Circuit.charge,ih,check_charge,List.length_cons]
    ring

theorem gather_apply (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool)
    (x : I) (b : Bits m) (is : List (Fin m)) (hn : is.Nodup) :
    (gather s e is).run T ψ ((idle p,b),dst,x) =
      ψ ((idle p,QROM.wordXor b (fun j => if j ∈ is then hit s e T x j else false)),dst,x) := by
  induction is generalizing b with
  | nil =>
    have clean : QROM.wordXor b (fun j => if j ∈ ([] : List (Fin m)) then hit s e T x j else false) =
        b := by funext j; simp [QROM.wordXor]
    rw [clean]
    rfl
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [gather,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,check_apply,ih _ hn]
    apply congrArg (fun v => ψ ((idle p,v),dst,x))
    funext j
    by_cases h : j = i
    · subst j
      simp [QROM.wordXor,flip,hi,hit]
    · simp [QROM.wordXor,flip,h]

theorem gather_clear (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool) (x : I) :
    (gather s e (List.finRange m)).run T ψ ((idle p,hit s e T x),dst,x) =
      ψ (zero p m,dst,x) := by
  rw [gather_apply s e T ψ dst x _ _ (List.nodup_finRange m)]
  have clean : QROM.wordXor (hit s e T x)
      (fun j => if j ∈ List.finRange m then hit s e T x j else false) = PortGate.blank _ := by
    funext j
    simp [QROM.wordXor,PortGate.blank]
  rw [clean]
  rfl

theorem gather_reverse (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool) (x : I) :
    ((gather s e (List.finRange m)).run T).symm ψ (zero p m,dst,x) =
      ψ ((idle p,hit s e T x),dst,x) := by
  have h := gather_clear s e T (((gather s e (List.finRange m)).run T).symm ψ) dst x
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

variable (mask : I → Bits m → Val a → Bool)

def write (w : Work p m a I) : Work p m a I :=
  (w.1,(fun j => w.2.1 j ^^ mask w.2.2 w.1.2 j),w.2.2)

theorem write_inv : Function.Involutive (write (p:=p) mask) := by
  intro w
  simp only [write,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def emit : Shared.Circuit p (Work p m a I) :=
  let g := gather (a:=a) s e (List.finRange m)
  .seq g (.seq (.fixed (invert (write (p:=p) mask) (write_inv mask))) (.inverse g))

theorem emit_apply (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool) (x : I) :
    (emit s e mask).run T ψ (zero p m,dst,x) =
      ψ (zero p m,(fun j => dst j ^^ mask x (hit s e T x) j),x) := by
  simp only [emit,Shared.Circuit.run,LinearIsometryEquiv.trans_apply]
  rw [gather_reverse,invert_apply]
  exact gather_clear s e T ψ _ x

theorem emit_charge (q l : ℕ) :
    (emit s e mask).charge q l = 4*m*q + (6*m+3)*l := by
  simp only [emit,Shared.Circuit.charge]
  rw [gather_charge,List.length_finRange]
  ring

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan
