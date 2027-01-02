import FreeDetect
import SynthSwitch

/-! A predicated binary query. The reply is read and erased at the same
address, independently of the state of the guard. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Hold
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumChallengeCell
open Physical.HeaderGate
open Shared.Circuit.Predicate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {n t : ℕ} {F I : Type} [Fintype F] [Fintype I]
    (test : F → Bool) (B : ℕ) (Y : Type) [Fintype Y]

def guarded (U : Unitary I) : Unitary (Space F B (Y × I)) :=
  switched test B (act fun _ : Y => U)

theorem guarded_trans (U V : Unitary I) :
    (guarded test B Y U).trans (guarded test B Y V) = guarded test B Y (U.trans V) := by
  unfold guarded
  rw [switched_trans]
  rfl

theorem guarded_on (U : Unitary I) (s : State (Space F B (Y × I)))
    (x : F) (b : QROM.Word B) (y : Y) (i : I) :
    guarded test B Y U s (x,b,y,i) =
      if test x then U (WithLp.toLp 2 fun j => s (x,b,y,j)) i else s (x,b,y,i) := by
  unfold guarded switched bundle
  change (if test x then act (fun _ : Y => U) else LinearIsometryEquiv.refl ℂ _)
    (WithLp.toLp 2 (fun j => s (x,b,j))) (y,i) = _
  cases test x <;> rfl

variable (bus : WidePort.Bus p n)

def portAddr (x : Space F B (Y × Register p n)) := x.2.2.2.2 ∘ bus.addr

def reply (b : Bits (p.secBytes*8)) : Unitary (Space F B (Y × Register p n)) :=
  guarded test B Y (bus.gate (fun _ => b) p)

def read : Program p (FreeDetect.Port p × Space F B (Y × Register p n)) :=
  FreeDetect.read (portAddr (F:=F) B Y bus) (reply test B Y bus)

theorem issue (coin : Coins p t) (h : Tape p) (T : Table p)
    (ha : WidePort.answer coin = WidePort.specification h) :
    Along (FreeDetect.ext p) (guarded test B Y (WidePort.privateGate bus coin))
      (gate h T (read test B Y bus)) := by
  refine FreeDetect.read_along _ _ h T _ ?_ ?_
  · rintro ψ ⟨x,b,y,i⟩
    rw [reply,WidePort.privateGate,ha,guarded_on,guarded_on]
    split
    · rfl
    · rfl
  · rintro b s t ⟨x,r,y,i⟩ he
    rw [reply,guarded_on,guarded_on]
    split
    · exact he (x,r,y,(i.1,bus.update (fun _ => b) i.2)) (bus.stable (fun _ => b) i.2)
    · exact he _ rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Hold
