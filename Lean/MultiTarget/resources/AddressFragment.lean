import AddressWireSafe
import SynthTransportScript
import AddressListing
import WidePortPins
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Physical.HeaderGate (Along)
variable {I : Type} [Fintype I]

/-- An occurrence carries its own gate witness. No function takes an
arbitrary unitary and tries to reconstruct the syntax of a circuit.
Both specifications hold at the same embedding for every table. -/
structure Fragment (e : I → Space p w) (a : Program p I) where
  code : List (Instr p w)
  logical : ∀ h T, Along e (gate h T a) (gate h T (run code))
  physical : ∀ {r : ℕ} (c : Coins p r) T,
    Along e (gate (PrivateCoins.eval c) T a) ((compile c code).run T)

namespace Fragment
variable {e : I → Space p w} {a b : Program p I}

def seq (x : Fragment e a) (y : Fragment e b) : Fragment e (.seq a b) where
  code := x.code ++ y.code
  logical h T := by
    rw [run_append]
    exact (x.logical h T).then_gate (y.logical h T)
  physical c T := by
    rw [compile_append]
    exact (x.physical c T).then_gate (y.physical c T)

def inverse (x : Fragment e a) : Fragment e (.inverse a) where
  code := dagger x.code
  logical h T := by
    rw [dagger_run]
    exact SynthTransport.adjoint (x.logical h T)
  physical c T := by
    rw [compile_adjoint]
    exact SynthTransport.adjoint (x.physical c T)

def legacy (m : Bus p) (xs : List (Op p w)) :
    Fragment (Prod.mk m) (block xs) where
  code := xs.map Instr.legacy
  logical h T := legacy_ok xs h T m
  physical c T := by
    rw [compiled_legacy]
    have h := legacy_ok xs (PrivateCoins.eval c) T m
    rw [legacy_run] at h
    exact h

def idle (e : I → Space p w) :
    Fragment e (.block (.fixed (LinearIsometryEquiv.refl ℂ _))) :=
  ⟨[],fun _ _ _ _ h => h,fun _ _ _ _ h => h⟩

theorem seq_fee (q : ℕ) (x : Fragment e a) (y : Fragment e b) :
    charge q (seq x y).code = charge q x.code + charge q y.code :=
  charge_append q _ _

theorem inverse_fee (q : ℕ) (x : Fragment e a) :
    charge q x.inverse.code = charge q x.code :=
  dagger_charge q _

theorem seq_size (x : Fragment e a) (y : Fragment e b) :
    (seq x y).code.length = x.code.length + y.code.length :=
  List.length_append

theorem inverse_size (x : Fragment e a) : x.inverse.code.length = x.code.length :=
  dagger_length _

end Fragment
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
