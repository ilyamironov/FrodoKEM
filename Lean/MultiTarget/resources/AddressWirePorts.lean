import WidePortShared
import BitDecode
import UniformAdjoint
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

/-! The two raw address buses are additional work wires. Replies use
the original header, so every existing reply instruction is reusable.
Queries are represented by oracle leaves in the existing program type. -/
abbrev Bus (p : Profile) := Bits (keyBits p) × Bits (bits p)
abbrev Space (p : Profile) (w : ℕ) := Bus p × Register p w
abbrev Pin (p : Profile) := Fin (keyBits p) ⊕ Fin (bits p)
def empty (p : Profile) : Bus p := (fun _ => false, fun _ => false)
def blank (p : Profile) := (initial p 0).1.2.1

def decodePrivate (p : Profile) (x : Bits (bits p)) :=
  (MatrixOracle.Demand.Binary.privatePart p (List.ofFn x)).getD (blank p)

theorem decode_ok (a : Figure5QuantumCPA.Addr p) :
    decodePrivate p (privateAddr p a) = a := by
  rw [decodePrivate,MatrixOracle.Demand.Binary.private_ok]
  rfl

/-- The inactive shared seed is a spectator, including when nonzero. -/
abbrev TExtra (p : Profile) (w : ℕ) :=
  Lane p × Bits (bits p) × Shared.Address p × PortH p × Bits w

def publicView (p : Profile) (w : ℕ) :
    Space p w ≃ QROM.Basis (Shared.Address p) (TExtra p w) (rowBits p) where
  toFun
    | ((x,y),((a,b),v),r) =>
      let pair := (WidePort.Switch.address p).symm x
      (pair.1,b,pair.2,y,a,v,r)
  invFun
    | (s,b,z,y,a,v,r) => ((WidePort.Switch.address p (s,z),y),((a,b),v),r)
  left_inv := by rintro ⟨⟨x,y⟩,⟨⟨a,b⟩,v⟩,r⟩; simp
  right_inv := by rintro ⟨s,b,z,y,a,v,r⟩; simp

def shared (p : Profile) (w : ℕ) : Program p (Space p w) :=
  .block (.lookup (H:=TExtra p w) (b:=rowBits p) (publicView p w) (publicCode p))

/-- Reindex the private oracle for its logical specification. The physical
implementation below uses Horner directly on raw bits. It needs no
address permutation. The old private address is idle at its reset value. -/
abbrev HExtra (p : Profile) (w : ℕ) := Bus p × PortT p × Bits w

def privateView (p : Profile) (w : ℕ) :
    Space p w ≃ QROM.Basis (Figure5QuantumCPA.Addr p) (HExtra p w) (p.secBytes*8) where
  toFun
    | (m,(u,a,b),r) => (Equiv.swap (blank p) (decodePrivate p m.2) a,b,m,u,r)
  invFun
    | (s,b,m,u,r) => (m,(u,Equiv.swap (blank p) (decodePrivate p m.2) s,b),r)
  left_inv := by rintro ⟨m,⟨u,a,b⟩,r⟩; simp
  right_inv := by rintro ⟨s,b,m,u,r⟩; simp

def privateHash (p : Profile) (w : ℕ) : Program p (Space p w) :=
  .lookup (R:=HExtra p w) (w:=p.secBytes*8) (privateView p w) (privateCode p)

variable (h : Tape p) (T : Table p) (ψ : State (Space p w))

theorem shared_at (s : Shared.Address p) (z : Lane p) (y : Bits (bits p))
    (a : Shared.Address p) (b : Bits (rowBits p)) (v : PortH p) (r : Bits w) :
    gate h T (shared p w) ψ ((WidePort.Switch.address p (s,z),y),((a,b),v),r) =
      ψ ((WidePort.Switch.address p (s,z),y),
        ((a,QROM.wordXor b (publicCode p (Shared.read T s))),v),r) :=
  Shared.query_apply (publicView p w) (publicCode p) T ψ s b (z,y,a,v,r)

theorem public_ok (s : Shared.Address p) (y : Bits (bits p))
    (a : Shared.Address p) (b : Bits (rowBits p)) (v : PortH p) (r : Bits w) :
    gate h T (shared p w) ψ ((publicAddr p s,y),((a,b),v),r) =
      ψ ((publicAddr p s,y),((a,QROM.wordXor b (publicCode p (Shared.read T s))),v),r) := by
  rw [← WidePort.Switch.canonical]
  exact shared_at h T ψ _ _ _ _ _ _ _

theorem private_ok (s : Figure5QuantumCPA.Addr p) (x : Bits (keyBits p))
    (u : PortT p) (b : Bits (p.secBytes*8)) (r : Bits w) :
    gate h T (privateHash p w) ψ ((x,privateAddr p s),(u,blank p,b),r) =
      ψ ((x,privateAddr p s),(u,blank p,QROM.wordXor b (privateCode p (h s))),r) := by
  have a := Program.xor_apply (privateView p w) (privateCode p) h ψ s b ((x,privateAddr p s),u,r)
  simp only [privateView,Equiv.coe_fn_symm_mk,decode_ok,Equiv.swap_apply_right] at a
  exact a

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
