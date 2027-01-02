import WidePort
import MatHeaderAlong
import MonitorAssembly

/-! Reading a binary address through a single private port. The first
lookup makes the word available to the controlled operation, the second
clears it. No information about the tape enters the program. Off-code
addresses are routed to a fixed address and mask the answer to zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.FreeDetect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumChallengeCell
open Physical.HeaderGate SHAKEMatrix Figure5MixtureSecurity GHS25.Selector GHSFrodo
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} [Fintype I]

abbrev Port (p : Profile) := PortH p

def clear (p : Profile) : Port p :=
  (Classical.arbitrary _,fun _ => false)

abbrev ext (p : Profile) {I : Type} (i : I) := (clear p, i)

theorem injective (p : Profile) : Function.Injective (ext p (I:=I)) :=
  fun _ _ h => congrArg Prod.snd h

local notation "A" => Figure5QuantumCPA.Addr p
local notation "B" => Bits (p.secBytes*8)
local notation "X" => Bits (bits p)

def decode (p : Profile) (x : Bits (bits p)) : Figure5QuantumCPA.Addr p :=
  Function.extend (privateAddr p) id (fun _ => (clear p).1) x

def coded (p : Profile) (x : Bits (bits p)) := privateAddr p (decode p x) = x

def tag (p : Profile) (x : Bits (bits p)) : Figure5QuantumCPA.Addr p :=
  if coded p x then .inr (.inl (Classical.arbitrary _)) else .inr (.inr (Classical.arbitrary _))

def mask (p : Profile) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) :=
  match a with
  | .inr (.inl _) => b
  | _ => fun _ => false

theorem masked (h : Tape p) (x : X) :
    mask p (tag p x) (privateCode p (h (decode p x))) = WidePort.specification h x := by
  by_cases ok : ∃ a, privateAddr p a = x
  · obtain ⟨a,rfl⟩ := ok
    rw [tag,ite_eq_left (show coded p _ from by
      rw [coded,decode,(privateAddr p).injective.extend_apply]; rfl)]
    rw [mask,decode,(privateAddr p).injective.extend_apply,WidePort.specification,
        (privateAddr p).injective.extend_apply]
    rfl
  · rw [tag,ite_eq_right (show ¬coded p x from fun he => ok ⟨_,he⟩),mask,WidePort.specification,
      Function.extend_apply' _ _ _ ok]
    simp

variable (addr : I → Bits (bits p)) (op : Bits (p.secBytes*8) → Unitary I)

def line (addr' : I → A) : Port p × I ≃ QROM.Basis A I (p.secBytes*8) where
  toFun x := (Equiv.swap (clear p).1 (addr' x.2) x.1.1,x.1.2,x.2)
  invFun y := ((Equiv.swap (clear p).1 (addr' y.2.2) y.1, y.2.1),y.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def request : Program p (Port p × I) :=
  .lookup (R:=I) (w:=p.secBytes*8) (line (decode p ∘ addr)) (privateCode p)

def middle : Unitary (Port p × I) :=
  Multiplex.relabel (line (tag p ∘ addr)) (act fun a => act fun y => op (mask p a y))

def read : Program p (Port p × I) :=
  .seq (request addr) (.seq (.block (.fixed (middle addr op))) (request addr))

theorem read_calls : (read addr op).calls = 2 := rfl

variable (h : Tape p) (T : Table p)

theorem request_at (s : State (Port p × I)) (x : I) (b : B) :
    gate h T (request addr) s (((clear p).1,b),x) =
      s (((clear p).1,QROM.wordXor b (privateCode p (h (decode p (addr x))))),x) := by
  let e := line (decode p ∘ addr)
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have he : D (xorGate (R:=I) (w:=p.secBytes*8) e (privateCode p) h s) =
      Reprogram.controlled (fun _ _ v => privateCode p v) h (D s) := by
    simp only [D,xorGate,Multiplex.relabel,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  let a := decode p (addr x)
  have eq := congrArg (fun t : State (QROM.Basis A I (p.secBytes*8)) => t (a,b,x)) he
  change gate h T (request addr) s (e.symm (a,b,x)) =
    s (e.symm (a, QROM.wordXor b (privateCode p (h a)),x)) at eq
  have good (z : B) : e.symm (a,z,x) = (((clear p).1,z),x) := by
    exact Prod.ext (Prod.ext (Equiv.swap_apply_right _ _) rfl) rfl
  rw [good,good] at eq
  exact eq

theorem middle_at (s : State (Port p × I)) (x : I) (b : B) :
    middle addr op s (((clear p).1,b),x) =
      op (mask p (tag p (addr x)) b) (WithLp.toLp 2 fun y =>
        s ((line (tag p ∘ addr)).symm (tag p (addr x),b,y))) x := by
  let e := line (tag p ∘ addr)
  have good : e (((clear p).1,b),x) = (tag p (addr x),b,x) :=
    Prod.ext (Equiv.swap_apply_left _ _) rfl
  rw [middle,Multiplex.relabel,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  change (act fun a : A => act fun y : B => op (mask p a y))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e) s)
      (e (((clear p).1,b),x)) = _
  rw [good]
  rfl

theorem read_along (V : Unitary I)
    (at_x : ∀ ψ x, V ψ x = op (WidePort.specification h (addr x)) ψ x)
    (locality : ∀ b (s t : State I) x, (∀ y, addr y = addr x → t y = s y) → op b t x = op b s x) :
    Along (ext p) V (gate h T (read addr op)) := by
  intro s t eq x
  change gate h T (request addr) (middle addr op (gate h T (request addr) t))
    (((clear p).1,fun _ => false),x) = _
  rw [request_at, show ∀ z : B, QROM.wordXor (fun _ => false) z = z from by
    intros z; funext i; simp [QROM.wordXor],middle_at,masked,at_x]
  apply locality
  intro y hy
  let z := privateCode p (h (decode p (addr x)))
  change gate h T (request addr) t ((line (tag p ∘ addr)).symm (tag p (addr x),z,y)) = _
  have good : (line (tag p ∘ addr)).symm (tag p (addr x),z,y) = (((clear p).1,z),y) := by
    rw [← hy]
    exact Prod.ext (Prod.ext (Equiv.swap_apply_right _ _) rfl) rfl
  rw [good,request_at,hy,show QROM.wordXor z (privateCode p (h (decode p (addr x)))) =
    (fun _ => false) from by funext i; simp [QROM.wordXor,z]]
  exact eq y

end
end Frodo.Security.SeedOnly.UniformGate.FreeDetect
