import AddressInstancePlan
import AddressInstanceMask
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

open Free.Compact.Placement Physical.Suffix

namespace Plan
variable [Fintype I] [Fintype R] {bit : I → Bool} {l : PortMap I bit n}
    (x₀ : I)

def placed (p : Profile) (l : PortMap I bit n) (x₀ : I) (i : I) : Space p (n+1) :=
  (empty p,l.embed p x₀ i)

theorem placed_eq : placed p l x₀ = Bridge.embed (Mask.shifted (pad l) (pad l x₀)) := by
  funext i
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change concat ((fun j => xor (l.put i j) (l.put x₀ j)),fun _ : Fin 1 => false) =
    QROM.wordXor (pad l i) (pad l x₀)
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro t
    simp only [pad,QROM.wordXor,low]
  · intro t
    simp only [pad,QROM.wordXor,high]
    rfl

def place {a : Program p I} (x : Fragment (Bridge.embed (pad l)) a) :
    Fragment (placed p l x₀) a where
  code := (Mask.transport (pad l x₀) x).code
  logical h T := by
    rw [placed_eq]
    exact (Mask.transport (pad l x₀) x).logical h T
  physical c T := by
    rw [placed_eq]
    exact (Mask.transport (pad l x₀) x).physical c T

def shared {view : I ≃ QROM.Basis (Shared.Address p) R (rowBits p)}
    (b : Plan l view (publicAddr p)) :
    Fragment (placed p l x₀) (.block (.lookup view (publicCode p))) :=
  place x₀ (Fragment.lookupT _ view _ _ b.padded)

def privateHash {view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8)}
    (b : Plan l view (privateAddr p)) :
    Fragment (placed p l x₀) (.lookup view (privateCode p)) :=
  place x₀ (Fragment.lookupH _ view _ _ b.padded)

theorem shared_cost {view : I ≃ QROM.Basis (Shared.Address p) R (rowBits p)}
    (b : Plan l view (publicAddr p)) (q : ℕ) :
    charge q (shared x₀ b).code ≤
      6*rowBits p + 2*keyBits p + 6*(8*p.seedSEBytes)+1 + 2*(n+1) ∧
    (shared x₀ b).code.length ≤ 6*rowBits p + 2*keyBits p + 1 + 2*(n+1) := by
  rw [← Bridge.chargeT (p:=p) (fun i => Fin.castAdd 1 (b.src i)) (last b.dst) q,
      ← Bridge.lengthT (p:=p) (fun i => Fin.castAdd 1 (b.src i)) (last b.dst)]
  exact Mask.transport_cost (pad l x₀) (Fragment.lookupT _ view _ _ b.padded) q

theorem private_cost {view : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R (p.secBytes*8)}
    (b : Plan l view (privateAddr p)) (q : ℕ) :
    charge q (privateHash x₀ b).code ≤
      6*(p.secBytes*8) + 2*bits p + queryWork q (bits p) + 2*(n+1) ∧
    (privateHash x₀ b).code.length ≤ 6*(p.secBytes*8) + 2*bits p + 1 + 2*(n+1) := by
  refine ⟨?_,?_⟩
  · refine (Mask.transport_cost (pad l x₀) (Fragment.lookupH _ view _ _ b.padded) q).1.trans ?_
    apply Nat.add_le_add_right
    exact (Bridge.chargeH (p:=p) (fun i => Fin.castAdd 1 (b.src i)) (last b.dst) q).le.trans
      (Nat.add_le_add_left (hash_cost p q) _)
  · rw [← Bridge.lengthH (p:=p) (fun i => Fin.castAdd 1 (b.src i)) (last b.dst)]
    exact (Mask.transport_cost (pad l x₀) (Fragment.lookupH _ view _ _ b.padded) q).2

end Plan
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
