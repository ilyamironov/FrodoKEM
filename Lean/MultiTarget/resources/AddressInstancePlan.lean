import AddressInstance
import PublicPlacement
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

structure Plan {bit : I → Bool} (l : PortMap I bit n) {A : Type}
    (view : I ≃ QROM.Basis A R m) (enc : A → Bits w) where
  src : Fin w → Fin n
  dst : Fin m ↪ Fin n
  route : Bridge.Route l.put view enc src dst

namespace Plan
variable {bit : I → Bool} {l : PortMap I bit n}
  {view : I ≃ QROM.Basis A R m} {enc : A → Bits w} {k : ℕ}
  (b : Plan l view enc)

def prepend (f : D ↪ Bits k) : Plan (l.left f) (Shared.Circuit.layout D view) enc where
  src j := Fin.natAdd k (b.src j)
  dst := ⟨fun j => Fin.natAdd k (b.dst j),by
    intro i j e
    apply b.dst.injective
    simpa using e⟩
  route := by
    constructor
    · intro a y r
      funext j
      exact (high (f r.1) (l.put (view.symm (a,y,r.2))) (b.src j)).trans
        (congrFun (b.route.address a y r.2) j)
    · intro a y r j
      exact (high (f r.1) (l.put (view.symm (a,y,r.2))) (b.dst j)).trans
        (b.route.target a y r.2 j)
    · intro a y y' r i
      refine Fin.addCases ?_ ?_ i
      · intro j _
        exact (low (f r.1) (l.put (view.symm (a,y,r.2))) j).trans
          (low (f r.1) (l.put (view.symm (a,y',r.2))) j).symm
      · intro j hj
        exact (high (f r.1) (l.put (view.symm (a,y,r.2))) j).trans
          ((b.route.frame a y y' r.2 j (fun i hi => hj i (congrArg (Fin.natAdd k) hi))).trans
            (high (f r.1) (l.put (view.symm (a,y',r.2))) j).symm)

def resize (e : n = k) : Plan (l.resize e) view enc := by subst k; exact b

def pad (l : PortMap I bit n) (i : I) : Bits (n+1) := concat (l.put i,fun _ => false)

def last (d : Fin m ↪ Fin n) : Fin m ↪ Fin (n+1) :=
  ⟨fun i => Fin.castAdd 1 (d i),by intro i j h; apply d.injective; simpa using h⟩

theorem padded :
    Bridge.Route (pad l) view enc (fun i => Fin.castAdd 1 (b.src i)) (last b.dst) := by
  constructor
  · intro a y r
    funext j
    exact (low (l.put (view.symm (a,y,r))) (fun _ : Fin 1 => false) (b.src j)).trans
      (congrFun (b.route.address a y r) j)
  · intro a y r j
    exact (low (l.put (view.symm (a,y,r))) (fun _ : Fin 1 => false) (b.dst j)).trans
      (b.route.target a y r j)
  · intro a y y' r i
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      rw [pad,pad,low,low]
      exact b.route.frame a y y' r j (fun i hi => hj i (congrArg (Fin.castAdd 1) hi))
    · intro j _
      rw [pad,pad,high,high]

end Plan
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
