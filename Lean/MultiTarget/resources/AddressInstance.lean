import AddressBridge
import AddressFragment
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open Physical.HeaderGate
attribute [local irreducible] Bridge.exchange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

variable [Fintype I] [Fintype R] (work : I → Bits w)

def Fragment.lookupT (view : I ≃ QROM.Basis (Shared.Address p) R (rowBits p))
    (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w)
    (route : Bridge.Route work view (publicAddr p) src dst) :
    Fragment (Bridge.embed work) (.block (.lookup view (publicCode p))) where
  code := Bridge.lookupT src dst
  logical := Bridge.alongT work view src dst route
  physical := Bridge.actualT work view src dst route

def Fragment.lookupH (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8))
    (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (route : Bridge.Route work view (privateAddr p) src dst) :
    Fragment (Bridge.embed work) (.lookup view (privateCode p)) where
  code := Bridge.lookupH src dst
  logical := Bridge.alongH work view src dst route
  physical := Bridge.actualH work view src dst route

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
