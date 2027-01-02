import AddressBridgeAlong
import AddressBridgePhysical

/-! Both lookup implementations realize the original leaf on the embedded
subspace for every choice of coins and shared table. The swap networks
contribute only local gates. -/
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

variable [Fintype I] [Fintype R] (work : I → Bits w)

theorem actualT (view : I ≃ QROM.Basis (Shared.Address p) R (rowBits p))
    (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w)
    (route : Route work view (publicAddr p) src dst) (c : Coins p q) (T : Table p) :
    Along (embed work)
      (gate (PrivateCoins.eval c) T (.block (.lookup view (publicCode p))))
      ((compile c (lookupT src dst)).run T) := by
  rw [compiledT]
  exact alongT work view src dst route (PrivateCoins.eval c) T

theorem actualH (view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8))
    (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (route : Route work view (privateAddr p) src dst) (c : Coins p q) (T : Table p) :
    Along (embed work)
      (gate (PrivateCoins.eval c) T (.lookup view (privateCode p)))
      ((compile c (lookupH src dst)).run T) := by
  intro s t eq i
  exact (compiledH work view src dst route c T t i).trans
    (alongH work view src dst route (PrivateCoins.eval c) T s t eq i)

theorem countsT (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w)
    (c : Coins p q) :
    (run (lookupT (p:=p) src dst)).calls = 0 ∧ (compile c (lookupT src dst)).queries = 1 := by
  have aux := (public_cost c src).2
  have zero := (exchange_cost (sharedRouter p) dst q).2.2
  erw [queries c,Program.weighted_calls] at aux ⊢
  unfold lookupT
  constructor
  · erw [weighted_append,weighted_append,zero,Nat.zero_add]
    exact aux.1
  · erw [weighted_append,weighted_append,zero,Nat.zero_add]
    exact aux.2

theorem countsH (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (c : Coins p q) :
    (run (lookupH (p:=p) src dst)).calls = 1 ∧ (compile c (lookupH src dst)).queries = 0 := by
  have aux := (private_cost c src).2
  have zero := (exchange_cost (hashRouter p) dst q).2.2
  erw [queries c,Program.weighted_calls] at aux ⊢
  unfold lookupH
  constructor
  · erw [weighted_append,weighted_append,zero,Nat.zero_add]
    exact aux.1
  · erw [weighted_append,weighted_append,zero,Nat.zero_add]
    exact aux.2

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
