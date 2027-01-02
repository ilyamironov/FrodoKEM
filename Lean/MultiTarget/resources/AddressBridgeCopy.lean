import AddressBridgeRoute
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}
attribute [local irreducible] exchange

theorem moveT (dst : Fin (rowBits p) ↪ Fin w) (v : Bits (rowBits p) → Bits w)
    (hv : Fits v dst) (u : Shared.Address p) (l : PortH p)
    (h : Tape p) (T : Table p) (ψ : State (Space p w)) (x y : Bits (rowBits p)) :
      gate h T (run (exchange (sharedRouter p) dst)) ψ (empty p,((u,x),l),v y) =
      ψ (empty p,((u,y),l),v x) := by
    have aux (a : Bits (rowBits p)) : (sharedView p).symm ((u,l),a) = ((u,a),l) := rfl
    have step := exchange_at (sharedRouter p) dst v hv (u,l) h T ψ (empty p) x y
    rw [aux,aux] at step
    exact step

theorem moveH (dst : Fin (p.secBytes*8) ↪ Fin w) (v : Bits (p.secBytes*8) → Bits w)
    (hv : Fits v dst) (u : PortT p)
    (h : Tape p) (T : Table p) (ψ : State (Space p w)) (x y : Bits (p.secBytes*8)) :
      gate h T (run (exchange (hashRouter p) dst)) ψ (empty p,(u,blank p,x),v y) =
      ψ (empty p,(u,blank p,y),v x) := by
    have aux (a : Bits (p.secBytes*8)) : (hashView p).symm ((blank p,u),a) = (u,blank p,a) := rfl
    have step := exchange_at (hashRouter p) dst v hv (blank p,u) h T ψ (empty p) x y
    rw [aux,aux] at step
    exact step

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
