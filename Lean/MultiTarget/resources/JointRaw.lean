import JointBus
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {w : ℕ} {I R : Type} [Fintype I] [Fintype R] {b : ℕ}

abbrev Reg (p : Profile) (w : ℕ) := AddressWire.Space p w

/-- The workspace alone distinguishes the source states. The header and
buses can therefore be borrowed to route a transaction. -/
structure Store (p : Profile) (w : ℕ) (I : Type) where
  put : I → Reg p w
  work : Function.Injective (fun i => (put i).2.2)

namespace Store
variable (d : Store p w I)

theorem inj : Function.Injective d.put :=
  fun _ _ h => d.work (congrArg (fun r => r.2.2) h)

def shared (a : I → Shared.Address p) (x : I × Bits (rowBits p)) : Reg p w :=
  ((publicAddr p (a x.1),(AddressWire.empty p).2),
    (((initial p w).1.1.1,x.2),(initial p w).1.2),(d.put x.1).2.2)

def secret (a : I → Figure5QuantumCPA.Addr p) (x : I × Bits (p.secBytes*8)) : Reg p w :=
  (((AddressWire.empty p).1,privateAddr p (a x.1)),
    ((initial p w).1.1,AddressWire.blank p,x.2),(d.put x.1).2.2)

theorem shared_inj (a : I → Shared.Address p) : Function.Injective (d.shared a) := by
  intro i j h
  exact Prod.ext (d.work (congrArg (fun r => r.2.2) h)) (congrArg (fun r => r.2.1.1.2) h)

theorem secret_inj (a : I → Figure5QuantumCPA.Addr p) : Function.Injective (d.secret a) := by
  intro i j h
  exact Prod.ext (d.work (congrArg (fun r => r.2.2) h)) (congrArg (fun r => r.2.1.2.2) h)

def sharedCall (v : I ≃ QROM.Basis (Shared.Address p) R b) (enc : Shared.Answer p ↪ Bits b) :=
  transaction d.put d.inj v enc (publicCode p) (d.shared fun i => (v i).1)
    (d.shared_inj _) false

def privateCall (v : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b) (enc : Field p ↪ Bits b) :=
  transaction d.put d.inj v enc (privateCode p) (d.secret fun i => (v i).1)
    (d.secret_inj _) true

end Store

structure Buses (h : Tape p) (T : Table p) (q : Bool → Unitary (Reg p w)) : Prop where
  self : ∀ b, q b = (q b).symm
  pub : q false = logicalAt h T w false
  priv : ∀ (s : State (Reg p w)) a y x,
    q true s (((AddressWire.empty p).1,privateAddr p a),
      ((initial p w).1.1,AddressWire.blank p,y),x) =
    s (((AddressWire.empty p).1,privateAddr p a),
      ((initial p w).1.1,AddressWire.blank p,QROM.wordXor y (privateCode p (h a))),x)

theorem logical_buses (h : Tape p) (T : Table p) (w : ℕ) :
    Buses h T (logicalAt h T w) :=
  ⟨logical_self h T w,rfl,fun s a y x => AddressWire.private_ok h T s a _ _ y x⟩

theorem seeded_buses {t : ℕ} (c : Coins p t) (T : Table p) (w : ℕ) :
    Buses (PrivateCoins.eval c) T (seededAt c T w) where
  self := seeded_self c T w
  pub := rfl
  priv s a y x :=
    (AddressWire.private_match c T s a _ _ y x).trans
      (AddressWire.private_ok (PrivateCoins.eval c) T s a _ _ y x)

variable (d : Store p w I) {h : Tape p} {T : Table p} {q : Bool → Unitary (Reg p w)}
    (ok : Buses h T q)
include ok

theorem shared_ok (v : I ≃ QROM.Basis (Shared.Address p) R b) (enc : Shared.Answer p ↪ Bits b) :
    Along d.put (Shared.query v enc T) (Item.eval q (d.sharedCall v enc)) := by
  apply transaction_ok _ _ _ _ _ _ _ _ _ (Shared.read T)
  · intro s x y
    rw [ok.pub]
    exact AddressWire.public_ok h T s (v x).1 _ _ y _ _
  · intro s x
    obtain ⟨⟨a,y,r⟩,rfl⟩ := v.symm.surjective x
    rw [Shared.query_apply,changeWord,v.apply_symm_apply]

theorem private_ok (v : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R b) (enc : Field p ↪ Bits b) :
    Along d.put (xorGate v enc h) (Item.eval q (d.privateCall v enc)) := by
  apply transaction_ok _ _ _ _ _ _ _ _ _ h
  · intro s x y
    exact ok.priv s (v x).1 y _
  · intro s x
    obtain ⟨⟨a,y,r⟩,rfl⟩ := v.symm.surjective x
    rw [Program.xor_apply,changeWord,v.apply_symm_apply]


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
