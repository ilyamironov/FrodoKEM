import AddressInstancePlace

/-! Instantiate the scan's public scratch and the direct private port
with the actual address and answer offsets used by the compact layout. -/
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

open Free.Compact.Placement Physical.Suffix QuantumSparseStorage.SlotGates

namespace Plan
variable {a : ℕ}

def scanPort (p : Profile) (m : ℕ) {bit : ((Val a → Bool) × I) → Bool}
    (tail : PortMap ((Val a → Bool) × I) bit n) :
    Plan (tail.left (scan p m)) (SynthScan.wire p m a I) (publicAddr p) where
  src i := Fin.castAdd n (Fin.castAdd m (Fin.castAdd (rowBits p) i))
  dst := ⟨fun j => Fin.castAdd n (Fin.castAdd m (Fin.natAdd (keyBits p) j)),by
    intro i j e
    simpa using e⟩
  route := by
    constructor
    · intro s y r
      funext i
      change concat (concat (concat (publicAddr p s,y),r.1),tail.put r.2)
        (Fin.castAdd n (Fin.castAdd m (Fin.castAdd (rowBits p) i))) = _
      rw [low,low,low]
    · intro s y r j
      change concat (concat (concat (publicAddr p s,y),r.1),tail.put r.2)
        (Fin.castAdd n (Fin.castAdd m (Fin.natAdd (keyBits p) j))) = _
      rw [low,low,high]
    · intro s y y' r i
      change (∀ j, i ≠ Fin.castAdd n (Fin.castAdd m (Fin.natAdd (keyBits p) j))) →
        concat (concat (concat (publicAddr p s,y),r.1),tail.put r.2) i =
        concat (concat (concat (publicAddr p s,y'),r.1),tail.put r.2) i
      refine Fin.addCases ?_ ?_ i
      · intro l
        refine Fin.addCases ?_ ?_ l
        · intro k
          refine Fin.addCases ?_ ?_ k
          · intro j _
            rw [low,low,low,low,low,low]
          · intro j h
            exact (h j rfl).elim
        · intro j _
          rw [low,high,low,high]
      · intro j _
        rw [high,high]

def direct (p : Profile) (I : Type) :
    FreeDetect.Port p × I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) I (p.secBytes*8) where
  toFun x := (x.1.1,x.1.2,x.2)
  invFun x := ((x.1,x.2.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def hashPort (p : Profile) {bit : I → Bool} (tail : PortMap I bit n) :
    Plan (tail.left (port p)) (direct p I) (privateAddr p) where
  src i := Fin.castAdd n (Fin.castAdd (p.secBytes*8) i)
  dst := ⟨fun j => Fin.castAdd n (Fin.natAdd (bits p) j),by intro i j e;simpa using e⟩
  route := by
    constructor
    · intro s y r
      funext i
      change concat (concat (privateAddr p s,y),tail.put r) (Fin.castAdd n
        (Fin.castAdd (p.secBytes*8) i)) = _
      rw [low,low]
    · intro s y r j
      change concat (concat (privateAddr p s,y),tail.put r) (Fin.castAdd n
        (Fin.natAdd (bits p) j)) = _
      rw [low,high]
    · intro s y y' r i
      change (∀ j, i ≠ Fin.castAdd n (Fin.natAdd (bits p) j)) →
        concat (concat (privateAddr p s,y),tail.put r) i =
        concat (concat (privateAddr p s,y'),tail.put r) i
      refine Fin.addCases ?_ ?_ i
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro j _
          rw [low,low,low,low]
        · intro j h
          exact (h j rfl).elim
      · intro j _
        rw [high,high]

end Plan
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
