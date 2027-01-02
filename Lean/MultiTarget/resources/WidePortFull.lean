import WidePortCircuit
import WidePortPins
import WideGate

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Simulation PrivateCoins Assembly Physical.Suffix MatrixOracle
namespace Full
open Physical.HeaderGate (Along)
variable {p : Profile} {w q k : ℕ}

abbrev Target (p : Profile) (w : ℕ) := Register p (Wide.span p w + 1)

theorem stored (x : Register p w) :
    Wide.store x = encode (initial p (Wide.extra p)) x := by
  rw [Wide.binary_store]
  rfl

variable (c : Coins p q) (T : Table p)

def lower : Op p w → Shared.Circuit p (Target p w)
  | .localGate g => (block (Wide.one g)).lower (PrivateCoins.eval c)
  | .tap j i => .fixed (tap w (Wide.extra p) j i).run
  | .drive j l i => .fixed (drive w (Wide.extra p) j l i).run
  | .privateHash => .fixed (privateGate (hashPins p w (Wide.extra p)) c)
  | .shared => shared p w (Wide.extra p)

def compile : List (Op p w) → Shared.Circuit p (Target p w)
  | [] => .fixed (LinearIsometryEquiv.refl ℂ _)
  | g::gs => .seq (lower c g) (compile gs)

theorem shared_ok (r : Register p k) (h : Tape p) :
    Along (encode (w:=w) r) (gate h T (Op.shared (p:=p) (w:=w)).lower)
      ((shared p w k).run T) := by
  intro s t agree x
  rw [shared_action,agree]
  rfl

theorem lower_ok (g : Op p w) :
    Along Wide.store (gate (PrivateCoins.eval c) T g.lower) ((lower c g).run T) := by
  cases g with
  | localGate l => exact Wide.one_ok (PrivateCoins.eval c) T l
  | tap j i =>
    rw [show Wide.store (p:=p) (n:=w) = encode (initial p (Wide.extra p)) from funext stored]
    exact tap_along _ j i
  | drive j l i =>
    rw [show Wide.store (p:=p) (n:=w) = encode (initial p (Wide.extra p)) from funext stored]
    exact drive_along _ j l i
  | privateHash =>
    intro s t agree x
    simp only [stored] at agree ⊢
    exact private_along (initial p (Wide.extra p)) x c T s t agree
  | shared =>
    rw [show Wide.store (p:=p) (n:=w) = encode (initial p (Wide.extra p)) from funext stored,lower]
    exact shared_ok T (initial p (Wide.extra p)) (PrivateCoins.eval c)

theorem along (xs : List (Op p w)) :
    Along Wide.store (gate (PrivateCoins.eval c) T (block xs)) ((compile c xs).run T) := by
  induction xs with
  | nil => exact fun _ _ agree => agree
  | cons g xs ih => exact (lower_ok c T g).then_gate ih

theorem reverse (xs : List (Op p w)) :
    Along Wide.store (gate (PrivateCoins.eval c) T (block (daggerBlock xs)))
      ((compile c xs).inverse.run T) := by
  rw [dagger_run]
  exact Wide.inverse (along c T xs)

end Full
end
end Frodo.Security.SeedOnly.UniformGate.WidePort
